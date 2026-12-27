import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s21719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486511163792654336024) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 8412670160794827784246) (lf 3691421747) (lf 3691421747)) (node (lf 104576584816600607743361050) (lf 1130517867491098672) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522857)) (node (node (lf 3288473613) (lf 1026932871938015272) (lf 3288473613) (lf 3288473613)) (node (lf 12953575601) (lf 15435907174) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 855785095276511268) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 1548437) (lf 9150449846254446313516) (lf 1548437) (lf 1548437)) (node (lf 113813212455107) (lf 8486484170782192386124) (lf 113813212455107) (lf 113813212455107)) (lf 974931) (lf 1144008871808172043)) (node (node (lf 88858040197222780681601030) (lf 1026930672914726964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1744981) (lf 1130488178797658132) (lf 1744981) (lf 1744981)) (lf 2056413) (lf 900803493189976088))) (node (node (node (lf 1409392645) (lf 1026915279751708712) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503480342) (lf 112163071557696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321741) (lf 138001460543550) (lf 6510321741) (lf 6510321741)) (lf 3309887)) (node (node (lf 10182836929063844724740) (lf 123152416636968) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 55530505183301) (lf 8043735284817523802176) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 8191327243009885143088) (lf 61029808365607) (lf 61029808365607)) (lf 3408249)) (node (node (lf 14966579355) (lf 954857686116761644) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082885) (lf 981901274113589332) (lf 114912724082885) (lf 114912724082885)) (lf 2023635) (lf 864791193341919286)) (node (node (lf 783720904639398026) (lf 1117009263874179124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 1130493676758532122) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099734106334) (lf 918817891967991832))) (node (node (node (lf 319495) (lf 139646432870440) (lf 319495) (lf 319495)) (node (lf 136902151184537) (lf 136352864600136) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321435) (lf 7010456379322219577356) (lf 15101321435) (lf 15101321435)) (lf 3195211)) (node (node (lf 48929945346069) (lf 1008900880973856812) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311429) (lf 1035933474525855808) (lf 125907840311429) (lf 125907840311429)) (lf 2040009) (lf 3383707)) (node (node (lf 11208532131) (lf 1116987273641803820) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 9371954915616207143002) (lf 14027448523) (lf 14027448523)) (lf 2007253) (lf 15436177510)) (node (node (lf 846773498580123812) (lf 1144050653250650164) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53332287332377) (lf 1130507971080994852) (lf 53332287332377) (lf 53332287332377)) (lf 3252619) (lf 105563317338136))) (node (node (node (lf 1155085) (lf 15033172008) (lf 1155085) (lf 1155085)) (node (lf 140200551833775) (lf 139652204838996) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018385) (lf 972878683977744396) (lf 53332690018385) (lf 53332690018385)) (lf 3440987)) (node (node (lf 14564139161) (lf 116559775957036) (lf 14564139161) (lf 14564139161)) (node (lf 48933703852101) (lf 9371954905720602493000) (lf 48933703852101) (lf 48933703852101)) (lf 17114718439) (lf 327691)) (node (node (lf 55528894341157) (lf 15435874356) (lf 55528894341157) (lf 55528894341157)) (node (lf 123709085556937) (lf 1144050653250650218) (lf 123709085556937) (lf 123709085556937)) (lf 2039929) (lf 981901276328181844)) (node (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 1130517866820010022) (lf 16711885001) (lf 16711885001)) (lf 3195157) (lf 7527172385566955733016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371972893730832941080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100067571941522) (lf 9371900852629469298742) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245001371) (lf 134702926594110) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 1812111379) (lf 981901273039798312) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 17046683754) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 828759099599880230) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 990895282450497676) (lf 9150485875051465343020) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 927853687049044106) (lf 8412724216084984234060) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007667) (lf 109955995041803)) (node (node (lf 100067236438178) (lf 954875276826345524) (lf 100067236438178) (lf 100067236438178)) (node (lf 46734814781461) (lf 134702523645972) (lf 46734814781461) (lf 46734814781461)) (lf 2105533) (lf 94568200896536))) (node (node (node (lf 4630683653) (lf 1144008871808172072) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 125357211287616) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 1130525565012131902) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 14295408773) (lf 1117018059967332392) (lf 14295408773) (lf 14295408773)) (node (lf 97926090784102505085681668) (lf 9150539929242110165056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219110) (lf 909834889216999492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506553)) (node (node (lf 1302681) (lf 8486484153190006341676) (lf 1302681) (lf 1302681)) (node (lf 936861435992506508) (lf 1008922871877861460) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056371) (lf 12885426187)) (node (node (lf 1417261) (lf 1035947767908483124) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 138001058578458) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2105599) (lf 1026904284635496472))) (node (node (node (lf 1638532) (lf 954863182198259752) (lf 1638532) (lf 1638532)) (node (lf 136351858475160) (lf 123158993305676) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862863) (lf 828752500785184780) (lf 140202833862863) (lf 140202833862863)) (lf 3244369)) (node (node (lf 101715094462613) (lf 1144008871808237612) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412634141899923931268) (lf 8412634141893413404744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 109412288176133265261609034) (lf 774702708119928856)) (node (node (lf 11476983971) (lf 954863182198259764) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 1144034160576118874) (lf 16040714443) (lf 16040714443)) (lf 8523800679) (lf 16644137080)) (node (node (lf 846773498580074636) (lf 116560447045686) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526963769417) (lf 1103496268921569316) (lf 66526963769417) (lf 66526963769417)) (lf 3449251) (lf 119856968712216))) (node (node (node (lf 11610988677) (lf 16643981352) (lf 11610988677) (lf 11610988677)) (node (lf 1144019871287656606) (lf 14630600794) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457315920) (lf 8781623033578455236620) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163)) (node (node (lf 10404368998033136959498) (lf 126455380754476) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14564270277) (lf 9371981927318366765128) (lf 14564270277) (lf 14564270277)) (lf 1144045712428351662) (lf 126450682626055)) (node (node (lf 125905692565637) (lf 900825483422728244) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008921229322191048) (lf 1130494775330652172) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 206716307144792) (lf 1144030862041055243)) (node (node (lf 12819226791) (lf 900819988146356278) (lf 12819226791) (lf 12819226791)) (node (lf 119311307448473) (lf 138001058709546) (lf 119311307448473) (lf 119311307448473)) (lf 3162391) (lf 9371846792941266337816)))) (node (node (node (node (lf 1597573) (lf 819749693805658152) (lf 1597573) (lf 1597573)) (node (lf 11363716796102272647188) (lf 1008906379203444790) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956933029609626) (lf 138002266783818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375413)) (node (node (lf 10403111059) (lf 116555346772008) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 8265042170506912530496) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382426148) (lf 909828290939273254) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3285391)) (node (node (lf 6375596055) (lf 8265060173910305767468) (lf 6375596055) (lf 6375596055)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (lf 111830139851395718072385586) (lf 123154631229492)) (node (node (lf 26940786663461) (lf 1035940071326974004) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632900) (lf 1130496975025029142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058959936684220) (lf 8264916047727113371672))) (node (node (node (lf 1351813) (lf 109955995041832) (lf 1351813) (lf 1351813)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 138004682096710) (lf 1843421) (lf 1843421)) (lf 3195205)) (node (node (lf 10256632912558071889926) (lf 1144050653250650152) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125908377182403) (lf 8486484164185122619456) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 999917876880851032) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375485)) (node (node (lf 1843353) (lf 1008900881645305900) (lf 1843353) (lf 1843353)) (node (lf 5436465227) (lf 1026937270387376212) (lf 5436465227) (lf 5436465227)) (lf 9224480056518695862450) (lf 14227767307)) (node (node (lf 59926403964941) (lf 123152416636980) (lf 59926403964941) (lf 59926403964941)) (node (lf 122060287918230) (lf 1130522264061280282) (lf 122060287918230) (lf 122060287918230)) (lf 17249018081) (lf 7379517368183718068248))) (node (node (node (lf 106507) (lf 1035927976698888232) (lf 106507) (lf 106507)) (node (lf 1581245) (lf 136353133035596) (lf 1581245) (lf 1581245)) (node (lf 14967070879) (lf 828755799320117260) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 12416393367) (lf 8043600165833586163756) (lf 12416393367) (lf 12416393367)) (node (lf 56629748359235) (lf 954873079279550536) (lf 56629748359235) (lf 56629748359235)) (lf 7315742797) (lf 864774700667502616)) (node (node (lf 15235113123) (lf 1144014369366392884) (lf 15235113123) (lf 15235113123)) (node (lf 101553310987325458780586000) (lf 9371972933313251541088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2040055) (lf 981896874993221643)) (node (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 12691792317210304249880) (lf 1130500274633703462) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3195149) (lf 10201415704))) (node (node (node (lf 81605370723245044590002182) (lf 954868679756480552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 828753600833699860) (lf 15101321425) (lf 15101321425)) (lf 3514795)) (node (node (lf 1269909) (lf 7379562415175108132908) (lf 1269909) (lf 1269909)) (node (lf 14564335817) (lf 8265096220299510841420) (lf 14564335817) (lf 14564335817)) (lf 2105553) (lf 94567328546860)) (node (node (lf 125355399856260) (lf 1008911876090232884) (lf 125355399856260) (lf 125355399856260)) (node (lf 1745107) (lf 1130507969470382092) (lf 1745107) (lf 1745107)) (lf 1007723) (lf 1144034160575987723)) (node (node (lf 1450033) (lf 8265060179407863906358) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1130517867088445482) (lf 1794139) (lf 1794139)) (lf 3293463) (lf 9150503878454858579992)))) (node (node (node (node (lf 1335443) (lf 918828887084204072) (lf 1335443) (lf 1335443)) (node (lf 11437260579116744491030) (lf 9371972910223507357750) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321755) (lf 118759604838488) (lf 6510321755) (lf 6510321755)) (lf 3522869)) (node (node (lf 1220629) (lf 1026940568519524392) (lf 1220629) (lf 1220629)) (node (lf 1017928978064244931) (lf 7822338327135587500096) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789637) (lf 1071957877524906022) (lf 15369789637) (lf 15369789637)) (lf 3391859)) (node (node (lf 1564831) (lf 9371864818334892130348) (lf 1564831) (lf 1564831)) (node (lf 59928551710733) (lf 1117004865827848268) (lf 59928551710733) (lf 59928551710733)) (lf 2007251) (lf 136348770959412)) (node (node (lf 1400875) (lf 981901273039798324) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400518164) (lf 137998776188950) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14093884496544902529086) (lf 9371720692151699734552))) (node (node (node (lf 11074183301) (lf 123151745187880) (lf 11074183301) (lf 11074183301)) (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1130525566220091472) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 12282159251) (lf 900814488306352172) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 1008911876761583680) (lf 125908377215173) (lf 125908377215173)) (lf 2040039) (lf 3473789)) (node (node (lf 2617548835) (lf 9150611975841031946284) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 9371981933915436531796) (lf 7449731147) (lf 7449731147)) (lf 958549) (lf 15033524320)) (node (node (lf 11068532859376786243596) (lf 1117018059967332404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 135254830104726) (lf 1130500274499485732) (lf 135254830104726) (lf 135254830104726)) (lf 17248821441) (lf 8264961083723387158552))) (node (node (node (lf 1155211) (lf 13422362664) (lf 1155211) (lf 1155211)) (node (lf 11732696719070564040734) (lf 125358553464916) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 17114587295) (lf 855785093665898508) (lf 17114587295) (lf 17114587295)) (lf 3539285)) (node (node (lf 14563877013) (lf 9150404810258172526636) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 9150566955237920948296) (lf 1646665) (lf 1646665)) (lf 7315497005) (lf 94560953106443)) (node (node (lf 55528894275619) (lf 14227767348) (lf 55528894275619) (lf 55528894275619)) (node (lf 123709085573325) (lf 9371981942711529554020) (lf 123709085573325) (lf 123709085573325)) (lf 17114783927) (lf 112159515033676)) (node (node (lf 7449600047) (lf 7379562420672666271798) (lf 7449600047) (lf 7449600047)) (node (lf 14564368537) (lf 138001058676774) (lf 14564368537) (lf 14564368537)) (lf 3211535) (lf 7822284261949826400280))) (node (node (node (lf 1433759) (lf 1035933474257109032) (lf 1433759) (lf 1433759)) (node (lf 106115691421873) (lf 126459138850916) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 828755800930730020) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 10403094669) (lf 8265006130714777223212) (lf 10403094669) (lf 10403094669)) (node (lf 58829979623499) (lf 9150539935839179931724) (lf 58829979623499) (lf 58829979623499)) (lf 140753461969072) (lf 918828891312324652)) (node (node (lf 30239321546787) (lf 918844280247222324) (lf 30239321546787) (lf 30239321546787)) (node (lf 1794259) (lf 1130522263121756172) (lf 1794259) (lf 1794259)) (lf 1007725) (lf 1144039658134208519)) (node (node (lf 12953460911) (lf 9150503894947532996662) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 138001058758704) (lf 52232909840411) (lf 52232909840411)) (lf 3178789) (lf 9150539907251877609496))))) (node (node (node (node (node (lf 155653) (lf 1008889886529028120) (lf 155653) (lf 155653)) (node (lf 3557187603) (lf 8486457137089800208438) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350219) (lf 1130522265537675312) (lf 122610379350219) (lf 122610379350219)) (lf 3195179)) (node (node (lf 5435957261) (lf 112157300195368) (lf 5435957261) (lf 5435957261)) (node (lf 17248559295) (lf 136354877866086) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 8191327236412815376420) (lf 15504007363) (lf 15504007363)) (lf 3539303)) (node (node (lf 1548429) (lf 7822320301741961707564) (lf 1548429) (lf 1548429)) (node (lf 120410416455883) (lf 981896876067078220) (lf 120410416455883) (lf 120410416455883)) (lf 974899) (lf 425995)) (node (node (lf 88859811084653856798556166) (lf 1035937872303685684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933972369429) (lf 1103472078591655956) (lf 48933972369429) (lf 48933972369429)) (lf 2056381) (lf 981868287690604568))) (node (node (node (lf 2483134469) (lf 1035922479140667432) (lf 2483134469) (lf 2483134469)) (node (lf 101717107957911) (lf 116561118134336) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820749) (lf 1130514569895690302) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 1144037459110920232) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 55531042054213) (lf 8265096213702441074752) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780423) (lf 8781623053369664536624) (lf 65428391780423) (lf 65428391780423)) (lf 3424633)) (node (node (lf 12819095703) (lf 9150539918246993887276) (lf 12819095703) (lf 12819095703)) (node (lf 121509793849541) (lf 9150566961834990714964) (lf 121509793849541) (lf 121509793849541)) (lf 2023603) (lf 954863185889493046)) (node (node (lf 95669055742090) (lf 1144030862041055284) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406036) (lf 1130494776270176282) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445881521099734106302) (lf 954846689523826712))) (node (node (node (lf 581639) (lf 12214255656) (lf 581639) (lf 581639)) (node (lf 105565532897432) (lf 139651399532616) (lf 105565532897432) (lf 105565532897432)) (node (lf 140202833862875) (lf 7453178237092054122508) (lf 140202833862875) (lf 140202833862875)) (lf 3244363)) (node (node (lf 153937533673492) (lf 1035922479140732972) (lf 153937533673492) (lf 153937533673492)) (node (lf 125908377182341) (lf 9150620994035402981440) (lf 125908377182341) (lf 125908377182341)) (lf 136354878750920) (lf 3408255)) (node (node (lf 11476967587) (lf 1144008871808679980) (lf 11476967587) (lf 11476967587)) (node (lf 14966989007) (lf 1026940568922259546) (lf 14966989007) (lf 14966989007)) (lf 8523817079) (lf 868363)) (node (node (lf 792728653582860428) (lf 105565330604086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865737) (lf 1103489671851704356) (lf 66526426865737) (lf 66526426865737)) (lf 3260675) (lf 109961363914776))) (node (node (node (lf 9887797105876965343236) (lf 15301640232) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 140200551833759) (lf 123159932829786) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 909804095509413900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473755)) (node (node (lf 14564139161) (lf 119858310889516) (lf 14564139161) (lf 14564139161)) (node (lf 1477229061188665412) (lf 1026930673317609544) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 16040911055) (lf 1138728)) (node (node (lf 55528894275589) (lf 868404) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027432137) (lf 1130485979237498892) (lf 14027432137) (lf 14027432137)) (lf 1693419988264583256) (lf 116555346771979)) (node (node (lf 11745452199) (lf 7822320307239519846454) (lf 11745452199) (lf 11745452199)) (node (lf 14564270233) (lf 1130525563401519142) (lf 14564270233) (lf 14564270233)) (lf 3227925) (lf 7822320290746845429784)))) (node (node (node (node (lf 1138821) (lf 9371981900930087698456) (lf 1138821) (lf 1138821)) (node (lf 29140480991253) (lf 8486484158687564480566) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 138001461477438) (lf 120410684874907) (lf 120410684874907)) (lf 3440941)) (node (node (lf 5570207763) (lf 1008922871206674472) (lf 5570207763) (lf 5570207763)) (node (lf 5570601027) (lf 139654620758136) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 855785095410728998) (lf 55531981545509) (lf 55531981545509)) (lf 3457387)) (node (node (lf 2080595991) (lf 9371846803936382615596) (lf 2080595991) (lf 2080595991)) (node (lf 981897982156300426) (lf 1008918473831350348) (lf 981897982156300426) (lf 981897982156300426)) (lf 811091) (lf 112155286732811)) (node (node (lf 126455515504802) (lf 981896874993221684) (lf 126455515504802) (lf 126455515504802)) (node (lf 51133264076869) (lf 1103500665894404116) (lf 51133264076869) (lf 51133264076869)) (lf 2007261) (lf 7379472332187444281368))) (node (node (node (lf 4630814725) (lf 100059182432296) (lf 4630814725) (lf 4630814725)) (node (lf 105015642841239) (lf 126456722931776) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810651) (lf 1130534361105285182) (lf 1810651) (lf 1810651)) (lf 3522881)) (node (node (lf 954846693886673028) (lf 1144039658134208552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111478853827) (lf 9371900858127027437632) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400238163494748198) (lf 936856486981271620) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3539321)) (node (node (lf 1581215) (lf 981879283881033772) (lf 1581215) (lf 1581215)) (node (lf 990906280989769868) (lf 9150593983432754987092) (lf 990906280989769868) (lf 990906280989769868)) (lf 1859795) (lf 13422362635)) (node (node (lf 26941055131685) (lf 1144034160575987764) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967054547) (lf 1130507970409906202) (lf 14967054547) (lf 14967054547)) (lf 17249067233) (lf 1035911484024455192))) (node (node (node (lf 13423018116) (lf 981884780365135912) (lf 13423018116) (lf 13423018116)) (node (lf 1116998273120780440) (lf 125358016593996) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140202833862815) (lf 7969732107153134878732) (lf 140202833862815) (lf 140202833862815)) (lf 3342673)) (node (node (lf 1253527) (lf 100067101294636) (lf 1253527) (lf 1253527)) (node (lf 8412670170696942895236) (lf 918844282260521032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 109412288167125515646877738) (lf 819738704393715736)) (node (node (lf 12013854883) (lf 1008906378532012084) (lf 12013854883) (lf 12013854883)) (node (lf 16040845519) (lf 9372063002007264231514) (lf 16040845519) (lf 16040845519)) (lf 8523800631) (lf 17046683659)) (node (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 1103500666968145956) (lf 53332287234073) (lf 53332287234073)) (lf 3514795) (lf 123155503644696))) (node (node (node (lf 13758472325) (lf 17046683688) (lf 13758472325) (lf 13758472325)) (node (lf 1144019871287591070) (lf 136354072559706) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401323098192) (lf 6051207677487115059220) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408225)) (node (node (lf 14698143899) (lf 11543593004) (lf 14698143899) (lf 14698143899)) (node (lf 14564270277) (lf 1144024264971468872) (lf 14564270277) (lf 14564270277)) (lf 2105583) (lf 136348770959400)) (node (node (lf 94569074278532) (lf 918839882200645684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (lf 16711884985) (lf 1008926172627337306)) (node (node (lf 16040452263) (lf 9150485880549023481910) (lf 16040452263) (lf 16040452263)) (node (lf 136903762026649) (lf 1130507971483648042) (lf 136903762026649) (lf 136903762026649)) (lf 3211543) (lf 7822338305145354944536)))) (node (node (node (node (lf 1204363) (lf 11543085096) (lf 1204363) (lf 1204363)) (node (lf 1387172460461588500) (lf 9150593966940080570422) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 9224362949183415074970) (lf 134704134553680) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391797)) (node (node (lf 12013756563) (lf 1117009263874179112) (lf 12013756563) (lf 12013756563)) (node (lf 15235326147) (lf 8412616123096857378880) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 936849888703545382) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309935)) (node (node (lf 6375858207) (lf 8412634126500250615852) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921925) (lf 9371972922318135263308) (lf 44535388921925) (lf 44535388921925)) (lf 2023669) (lf 125351036878859)) (node (node (lf 1333091880732508196) (lf 112157300195380) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 102762974726248130400632852) (lf 1130500273559961622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089087) (lf 8412490000317058220056))) (node (node (node (lf 1613957) (lf 112155286732840) (lf 1613957) (lf 1613957)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1130517869235929162) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 10256632915856606773254) (lf 819749693805723692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747322053) (lf 9150566950839874437184) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1071975470918910040) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 1843393) (lf 9150593961442522431532) (lf 1843393) (lf 1843393)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (lf 2007157) (lf 14228217940)) (node (node (lf 26941055082509) (lf 1117015860944044084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568621060246) (lf 1130525562596212762) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17249018049) (lf 7527091320773662916632))) (node (node (node (lf 221195) (lf 100062672109608) (lf 221195) (lf 221195)) (node (lf 1548461) (lf 139651667968076) (lf 1548461) (lf 1548461)) (node (lf 140202699612367) (lf 7453250294686092181516) (lf 140202699612367) (lf 140202699612367)) (lf 3424597)) (node (node (lf 14563877015) (lf 8264961094718503436332) (lf 14563877015) (lf 14563877015)) (node (lf 12027628456416746422278) (lf 9150539933640156676168) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7315742765) (lf 900803497686532120)) (node (node (lf 8338730055520019054755) (lf 12885426228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396576851988690042896) (lf 9371981940512506298464) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16712130743) (lf 981896878281670732)) (node (node (lf 7449468971) (lf 12214681654) (lf 7449468971) (lf 7449468971)) (node (lf 15101272277) (lf 101166210785318) (lf 15101272277) (lf 15101272277)) (lf 3244301) (lf 136349643374616))) (node (node (node (lf 1302667) (lf 981890277923356712) (lf 1302667) (lf 1302667)) (node (lf 175926223028272) (lf 15033253984) (lf 175926223028272) (lf 175926223028272)) (node (lf 9445746397716005191888) (lf 828753600967917590) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375461)) (node (node (lf 1269901) (lf 7527136367765052981292) (lf 1269901) (lf 1269901)) (node (lf 1712329) (lf 8412670172889455689804) (lf 1712329) (lf 1712329)) (lf 2105521) (lf 11543085063)) (node (node (lf 1026915284114751620) (lf 1026926274868150324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698586323) (lf 137998105100300) (lf 14698586323) (lf 14698586323)) (lf 1007707) (lf 1026943869671735392)) (node (node (lf 35737416605737) (lf 8412634131997808754742) (lf 35737416605737) (lf 35737416605737)) (node (lf 52233044189259) (lf 1130522265135022122) (lf 52233044189259) (lf 52233044189259)) (lf 3490073) (lf 8265096191712208519192)))) (node (node (node (node (lf 1597587) (lf 954857684640038952) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 1035927976967716918) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 138003206307928) (lf 6241869909) (lf 6241869909)) (lf 3359031)) (node (node (lf 46732801122323) (lf 1035947767908483112) (lf 46732801122323) (lf 46732801122323)) (node (lf 1613893) (lf 8412634137495366893632) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 828759099868315690) (lf 15369543845) (lf 15369543845)) (lf 3506547)) (node (node (lf 1826975) (lf 8043735273822407524396) (lf 1826975) (lf 1826975)) (node (lf 44535388872717) (lf 1144026463994724428) (lf 44535388872717) (lf 44535388872717)) (lf 2007219) (lf 139646432870411)) (node (node (lf 58826892337187) (lf 1008922871206674484) (lf 58826892337187) (lf 58826892337187)) (node (lf 117112149942421) (lf 1130514567211335702) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902398014) (lf 819738698689445912))) (node (node (node (lf 13221666949) (lf 126450682724392) (lf 13221666949) (lf 13221666949)) (node (lf 106115288719513) (lf 125357748158536) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701915) (lf 1130534362313244752) (lf 69825498701915) (lf 69825498701915)) (lf 3260743)) (node (node (lf 12282224791) (lf 918828887084269612) (lf 12282224791) (lf 12282224791)) (node (lf 117111478853765) (lf 9150593972437638709312) (lf 117111478853765) (lf 117111478853765)) (lf 1892553) (lf 3506557)) (node (node (lf 2885984291) (lf 9371972904725949218860) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 1144030862041235540) (lf 6375989319) (lf 6375989319)) (lf 958517) (lf 15301640203)) (node (node (lf 97318390292645) (lf 1144039658134208564) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 134702523777060) (lf 1777753) (lf 1777753)) (lf 3162371) (lf 8412535036313332006936))) (node (node (node (lf 1269899) (lf 13690830888) (lf 1269899) (lf 1269899)) (node (lf 140200686117047) (lf 126458065109076) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 882806691430170636) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277145)) (node (node (lf 12416393365) (lf 105564659515436) (lf 12416393365) (lf 12416393365)) (node (lf 44535120453701) (lf 8412724213885960978504) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 94567328481320)) (node (node (lf 29140078370853) (lf 14630469684) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448525) (lf 1117018059967381604) (lf 14027448525) (lf 14027448525)) (lf 2023655) (lf 1117004867103031372)) (node (node (lf 11879702699) (lf 7822284278442500816950) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 1130507971215212582) (lf 15101272265) (lf 15101272265)) (lf 3244303) (lf 8265006119719660945432))) (node (node (node (lf 1695903) (lf 105560230330408) (lf 1695903) (lf 1695903)) (node (lf 12953575613) (lf 15301689444) (lf 12953575613) (lf 12953575613)) (node (lf 6778806339) (lf 7969759141945038684196) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 12684845205) (lf 8412580083304722071596) (lf 12684845205) (lf 12684845205)) (node (lf 58829979639883) (lf 9371900864724097204300) (lf 58829979639883) (lf 58829979639883)) (lf 958547) (lf 981879286095626284)) (node (node (lf 30239724216359) (lf 954873077803057204) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 1130525561656688652) (lf 1728707) (lf 1728707)) (lf 893021) (lf 1144039658134208523)) (node (node (lf 12953460909) (lf 9371864823832450269238) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 1130507971886301232) (lf 50033349713947) (lf 50033349713947)) (lf 3309863) (lf 9371900836136794882072))))) (node (node (node (node (node (lf 548869) (lf 9150593950447406153752) (lf 548869) (lf 548869)) (node (lf 12282388643) (lf 954863183674900534) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 1130525564072607792) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 5436219409) (lf 1117004865827602472) (lf 5436219409) (lf 5436219409)) (node (lf 12953526449) (lf 139653412798566) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 8781623046772594769956) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 1810573) (lf 8265042159511796252716) (lf 1810573) (lf 1810573)) (node (lf 120410282221763) (lf 9150566957436944203852) (lf 120410282221763) (lf 120410282221763)) (lf 1007715) (lf 1138740)) (node (node (lf 88859811120685952352403462) (lf 1117002666804314164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132995625029) (lf 1130494775867523092) (lf 51132995625029) (lf 51132995625029)) (lf 2105589) (lf 1143997876691861528))) (node (node (node (lf 4630618117) (lf 94565113888808) (lf 4630618117) (lf 4630618117)) (node (lf 105015777091751) (lf 119859653066816) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1130517868430622782) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 14295408787) (lf 1035953265466703912) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 8412670166292385923136) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 909831590682116158) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 14966579351) (lf 9371900847131911159852) (lf 14966579351) (lf 14966579351)) (node (lf 112713566560397) (lf 9371927890719907987540) (lf 112713566560397) (lf 112713566560397)) (lf 2056419) (lf 1026920777309929483)) (node (node (lf 94569476931722) (lf 1008926169741606964) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 1130496975293464602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445881521099733975230) (lf 981868287690702872))) (node (node (node (lf 1245316) (lf 900819985864507432) (lf 1245316) (lf 1245316)) (node (lf 136352328261814) (lf 116561923440716) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 8191048000041778364428) (lf 15101321423) (lf 15101321423)) (lf 3457357)) (node (node (lf 10268893333) (lf 94565113954348) (lf 10268893333) (lf 10268893333)) (node (lf 8412670172896167502018) (lf 1116998268758081600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030211084363) (lf 3441023)) (node (node (lf 12013838499) (lf 12214255668) (lf 12013838499) (lf 12013838499)) (node (lf 16040730831) (lf 1035947768177016922) (lf 16040730831) (lf 16040730831)) (lf 8121147495) (lf 1138794)) (node (node (lf 846773498580123788) (lf 109963377180726) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972287513) (lf 134701180829732) (lf 48933972287513) (lf 48933972287513)) (lf 3293443) (lf 112160387203096))) (node (node (node (lf 81000834017446539126980612) (lf 15435874344) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864796144030826654) (lf 125358956118106) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348696) (lf 8781559983183671934988) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490139)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 14027399365) (lf 9150611991234194735176) (lf 14027399365) (lf 14027399365)) (lf 17114718415) (lf 119856096297000)) (node (node (lf 88255274378863047984037892) (lf 16643981364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101206733) (lf 1103472078054785036) (lf 15101206733) (lf 15101206733)) (lf 206716307161204) (lf 116557561544788)) (node (node (lf 12819226795) (lf 8265042165009354391606) (lf 12819226795) (lf 12819226795)) (node (lf 16711884953) (lf 1130534359494672422) (lf 16711884953) (lf 16711884953)) (lf 3277077) (lf 8412616101106624823320)))) (node (node (node (node (lf 1204357) (lf 1143997876692402200) (lf 1204357) (lf 1204357)) (node (lf 1387172460461703204) (lf 8412724203990356328502) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675210) (lf 134703329247300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522861)) (node (node (lf 1812127763) (lf 1026937269984591912) (lf 1812127763) (lf 1812127763)) (node (lf 5033746499) (lf 7822320312737077985344) (lf 5033746499) (lf 5033746499)) (node (lf 59930162274341) (lf 882806693175001126) (lf 59930162274341) (lf 59930162274341)) (lf 3506539)) (node (node (lf 4228112411) (lf 7822338316140471222316) (lf 4228112411) (lf 4228112411)) (node (lf 981896882577490058) (lf 9150593979034708475980) (lf 981896882577490058) (lf 981896882577490058)) (lf 811059) (lf 112159514787892)) (node (node (lf 126456052375714) (lf 1008918473160097844) (lf 126456052375714) (lf 126456052375714)) (node (lf 51133264076821) (lf 1130525562193559572) (lf 51133264076821) (lf 51133264076821)) (lf 2007229) (lf 7822194189957278826520))) (node (node (node (lf 1155205) (lf 426024) (lf 1155205) (lf 1155205)) (node (lf 135802505322647) (lf 12885770304) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 138002265882694) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 1237015) (lf 1144040757645852712) (lf 1237015) (lf 1237015)) (node (lf 117111747289283) (lf 8265123235300205346880) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007335) (lf 936859785516154954) (lf 15504007335) (lf 15504007335)) (lf 3187075)) (node (node (lf 1843359) (lf 9371927868729675431980) (lf 1843359) (lf 1843359)) (node (lf 990904631520952460) (lf 9371954912317672259668) (lf 990904631520952460) (lf 990904631520952460)) (lf 1859763) (lf 13690830859)) (node (node (lf 26941055131661) (lf 1026943867054456884) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967054487) (lf 137999044624410) (lf 14967054487) (lf 14967054487)) (lf 17249067201) (lf 1143997876691959832))) (node (node (node (lf 1638552) (lf 1008906378532012072) (lf 1638552) (lf 1638552)) (node (lf 136352328261784) (lf 126457528238156) (lf 136352328261784) (lf 136352328261784)) (node (lf 14967070927) (lf 828753600296828940) (lf 14967070927) (lf 14967070927)) (lf 3277139)) (node (node (lf 12416393367) (lf 7527091331768779194412) (lf 12416393367) (lf 12416393367)) (node (lf 8412670172895966150788) (lf 9371864833728054919240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 109412288176132714901618730) (lf 10200743947)) (node (node (lf 15235080355) (lf 1026920777309929524) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 8486529217773582450784) (lf 1712209) (lf 1712209)) (lf 7986798647) (lf 1008916277022687304)) (node (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 1130534359360454692) (lf 66526963769369) (lf 66526963769369)) (lf 3547567) (lf 125354526933016))) (node (node (node (lf 13758734477) (lf 900825483422728232) (lf 13758734477) (lf 13758734477)) (node (lf 9371810785588483047582) (lf 139652607492186) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025212113) (lf 6125057704176870785044) (lf 123710025212113) (lf 123710025212113)) (lf 3440993)) (node (node (lf 14698111123) (lf 136350985551916) (lf 14698111123) (lf 14698111123)) (node (lf 1646789) (lf 9372062992111659581512) (lf 1646789) (lf 1646789)) (lf 1958097) (lf 139646432772107)) (node (node (lf 125355869642914) (lf 954868679756480564) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107603027) (lf 1130500272888872972) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812229816) (lf 1026940568519524363)) (node (node (lf 16040583343) (lf 9371846809433940754486) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930329) (lf 138000118366250) (lf 136904298930329) (lf 136904298930329)) (lf 3227927) (lf 8265060162915189489688)))) (node (node (node (node (lf 1335435) (lf 864785690750451752) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 138002669437008) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424565)) (node (node (lf 14161240211) (lf 1144030862041055272) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 972878685722574886) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3482023)) (node (node (lf 1302683) (lf 918828889097732140) (lf 1302683) (lf 1302683)) (node (lf 44535388921869) (lf 1035940071595622476) (lf 44535388921869) (lf 44535388921869)) (lf 2056437) (lf 125353654517812)) (node (node (lf 162730472685604) (lf 1117004865827602484) (lf 162730472685604) (lf 162730472685604)) (node (lf 102762974708232082422267924) (lf 138001058545686) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 69826438225983) (lf 8486276976612030644248))) (node (node (node (lf 11074117765) (lf 116553870114856) (lf 11074117765) (lf 11074117765)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 1130525565817438282) (lf 1810645) (lf 1810645)) (lf 3162439)) (node (node (lf 10268893331) (lf 11543150636) (lf 10268893331) (lf 10268893331)) (node (lf 125907840344261) (lf 8412724209487914467392) (lf 125907840344261) (lf 125907840344261)) (node (lf 16711999717) (lf 7674755369545411149892) (lf 16711999717) (lf 16711999717)) (lf 3416479)) (node (node (lf 123158188507288) (lf 9371954890327439704108) (lf 123158188507288) (lf 123158188507288)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (lf 991349) (lf 14630469643)) (node (node (lf 11068262641749675245580) (lf 1144037459110920244) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135254427451542) (lf 1130534358689366042) (lf 135254427451542) (lf 135254427451542)) (lf 2105569) (lf 7822239225953552613400))) (node (node (node (lf 352267) (lf 1116992771199516712) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 7969759128750899150860) (lf 140202699612319) (lf 140202699612319)) (lf 3473749)) (node (node (lf 1253525) (lf 8412535047308448284716) (lf 1253525) (lf 1253525)) (node (lf 12027736546106405347334) (lf 9371900862525073948744) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7315693645) (lf 981868290979348504)) (node (node (lf 1351717) (lf 13422362676) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 9372063005305799114848) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 17114783975) (lf 1008918476045942860)) (node (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (node (lf 14564368585) (lf 134702523793446) (lf 14564368585) (lf 14564368585)) (lf 3326221) (lf 139648178307096))) (node (node (node (lf 1433739) (lf 1008911876090232872) (lf 1433739) (lf 1433739)) (node (lf 21475369022) (lf 136354475212896) (lf 21475369022) (lf 21475369022)) (node (lf 1859683) (lf 828753601236353050) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 1548443) (lf 7822284272944942678060) (lf 1548443) (lf 1548443)) (node (lf 1777865) (lf 8486457149184428113996) (lf 1777865) (lf 1777865)) (lf 1712305) (lf 11543085067)) (node (node (lf 125355869642884) (lf 1035933474257109044) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (lf 2089211) (lf 1117015862219309152)) (node (node (lf 91880723694654925561987088) (lf 8486421108292781178934) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133398278219) (lf 1130525563669954602) (lf 51133398278219) (lf 51133398278219)) (lf 3162395) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597603) (lf 981879282806915112) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 9371981917422762115126) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 138003608961118) (lf 6241869901) (lf 6241869901)) (lf 3424567)) (node (node (lf 46732801155093) (lf 1144034160575987752) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042021443) (lf 918839884214009920) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099004218327990436) (lf 972878685991010346) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 10671579287) (lf 8265096202707324796972) (lf 10671579287) (lf 10671579287)) (node (lf 59928551661581) (lf 8265123246295321624660) (lf 59928551661581) (lf 59928551661581)) (lf 2056439) (lf 12214255627)) (node (node (lf 10994466657705893576714) (lf 1026937269984591924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510599237829) (lf 1130517865746268182) (lf 121510599237829) (lf 121510599237829)) (lf 140204310257855) (lf 10200973336))) (node (node (node (lf 13221798021) (lf 7113965608) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 126457259802696) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451407) (lf 1130534363252768862) (lf 69825364451407) (lf 69825364451407)) (lf 3293511)) (node (node (lf 819742003801809042) (lf 954857684640104492) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 125908377247941) (lf 1026926275271098432) (lf 125908377247941) (lf 125908377247941)) (lf 2040037) (lf 3539325)) (node (node (lf 3422855203) (lf 1035922479409578028) (lf 3422855203) (lf 3422855203)) (node (lf 7449731143) (lf 9372062998708729348180) (lf 7449731143) (lf 7449731143)) (lf 2040053) (lf 15301959780)) (node (node (lf 97318390292621) (lf 1144040757645852724) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 101166076616740) (lf 53332287332425) (lf 53332287332425)) (lf 3195139) (lf 819738702179123224))) (node (node (node (lf 1400971) (lf 14227767336) (lf 1400971) (lf 1400971)) (node (lf 140200686117039) (lf 14227947604) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 909828289194442764) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 1515673) (lf 109962706092076) (lf 1515673) (lf 1515673)) (node (lf 48933166964805) (lf 1008916274808094792) (lf 48933166964805) (lf 48933166964805)) (lf 69826438324327) (lf 3489988619)) (node (node (lf 55528357437477) (lf 15033172020) (lf 55528357437477) (lf 55528357437477)) (node (lf 123709085573321) (lf 1144039658134257764) (lf 123709085573321) (lf 123709085573321)) (lf 16577781943) (lf 1144026463994478603)) (node (node (lf 11879702695) (lf 8043645207327418089526) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 137999849930790) (lf 16711950553) (lf 16711950553)) (lf 3293455) (lf 8412580072309605793816))) (node (node (node (lf 1695919) (lf 981896874993221672) (lf 1695919) (lf 1695919)) (node (lf 106115691389105) (lf 136354743648356) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 828759099465662500) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 14832328845) (lf 8486367059599694495788) (lf 14832328845) (lf 14832328845)) (node (lf 99739700883462732043010058) (lf 8265123241897275113548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007735) (lf 94567328989228)) (node (node (lf 56628540153895) (lf 981894675969933364) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728659) (lf 1130534357749841932) (lf 1728659) (lf 1728659)) (lf 1711434936395595868) (lf 139646433312779)) (node (node (lf 105564995961004) (lf 8043735279319965663286) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825608357357961290) (lf 1130511270421233712) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408169) (lf 8486484142194890063896))))) (node (node (node (node (node (lf 548883) (lf 8486529178191163850776) (lf 548883) (lf 548883)) (node (lf 12282388627) (lf 9150539923744552026166) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 1130534360165761072) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 1543675923) (lf 1144026463994478632) (lf 1543675923) (lf 1543675923)) (node (lf 9445602264933595545776) (lf 16643981418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 828755801064947750) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391851)) (node (node (lf 12684796045) (lf 900814490588217388) (lf 12684796045) (lf 12684796045)) (node (lf 8043708269824413548682) (lf 9371927886321861476428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007699) (lf 105557411659787)) (node (node (lf 127005875298467) (lf 1144024264971190324) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132995624981) (lf 1130500273425743892) (lf 51132995624981) (lf 51132995624981)) (lf 2105565) (lf 6715389545532692463640))) (node (node (node (lf 2483200005) (lf 1116987273641295912) (lf 2483200005) (lf 2483200005)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 1130522266477199422) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 14295441557) (lf 125351439925288) (lf 14295441557) (lf 14295441557)) (node (lf 55531042021381) (lf 954868681233039424) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219142) (lf 972881985465417790) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473785)) (node (node (lf 14966841503) (lf 8265123224305089069100) (lf 14966841503) (lf 14966841503)) (node (lf 990906280989769924) (lf 8412724220483030745172) (lf 990906280989769924) (lf 990906280989769924)) (lf 2056403) (lf 1116992772475125814)) (node (node (lf 95668988559498) (lf 1026940568519524404) (lf 95668988559498) (lf 95668988559498)) (node (lf 9003002017000365523092) (lf 1130500273828397082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249067257) (lf 1008889885857579032))) (node (node (node (lf 13423018116) (lf 918834384642424872) (lf 13423018116) (lf 13423018116)) (node (lf 1116998273120780440) (lf 119860458373196) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17114603743) (lf 8781343810401557757964) (lf 17114603743) (lf 17114603743)) (lf 3178833)) (node (node (lf 10268893333) (lf 1116987273641361452) (lf 10268893333) (lf 10268893333)) (node (lf 7822338331541218279556) (lf 9372062987713613070400) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076604459) (lf 3539327)) (node (node (lf 15235063971) (lf 918834384642424884) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 1117012562409242714) (lf 14966972619) (lf 14966972619)) (lf 8121147447) (lf 16643981323)) (node (node (lf 846771849111306380) (lf 112162400469046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426865689) (lf 1130514568150859812) (lf 66526426865689) (lf 66526426865689)) (lf 3318163) (lf 116558433779736))) (node (node (node (lf 9887797121270128132100) (lf 868392) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1144019871287656622) (lf 126458467762266) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401457348688) (lf 8191327223218675843084) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293535)) (node (node (lf 1270031589404983306) (lf 125355869110316) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14027399365) (lf 1035937872572366920) (lf 14027399365) (lf 14027399365)) (lf 17114718383) (lf 125353654517800)) (node (node (lf 125905692565667) (lf 17046683700) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101206729) (lf 1130493675819008012) (lf 15101206729) (lf 15101206729)) (lf 1693419988264583256) (lf 1144030862041055239)) (node (node (lf 16040452267) (lf 8412616117599299239990) (lf 16040452267) (lf 16040452267)) (node (lf 123709622493385) (lf 1130500274902138922) (lf 123709622493385) (lf 123709622493385)) (lf 3326229) (lf 9150485864056349065240)))) (node (node (node (node (lf 1335429) (lf 94561490010152) (lf 1335429) (lf 1335429)) (node (lf 1387172460461703188) (lf 8486511180285328752694) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675162) (lf 16443179078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178801)) (node (node (lf 10134659219) (lf 1035944469373550632) (lf 10134659219) (lf 10134659219)) (node (lf 13624713411) (lf 8043681241621995257920) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 101166210400294) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244399)) (node (node (lf 4228112407) (lf 8043699245025388494892) (lf 4228112407) (lf 4228112407)) (node (lf 981897982089117834) (lf 1026932872340865100) (lf 981897982089117834) (lf 981897982089117834)) (lf 679987) (lf 119856096297012)) (node (node (lf 126456052433063) (lf 1026932871938015284) (lf 126456052433063) (lf 126456052433063)) (node (lf 48933972254741) (lf 1130488178931875862) (lf 48933972254741) (lf 48933972254741)) (lf 1810621) (lf 8043555118842196099096))) (node (node (node (lf 1220741) (lf 105557411659816) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 136352327729216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 138002668585030) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 10256524826167014998022) (lf 139646433312808) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125907840311491) (lf 8412697187890150195264) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 972888582535184458) (lf 16040911015) (lf 16040911015)) (lf 3219847)) (node (node (lf 1581209) (lf 8412724198492798189612) (lf 1581209) (lf 1581209)) (node (lf 990906280989720716) (lf 8486529211176512684116) (lf 990906280989720716) (lf 990906280989720716)) (lf 1728691) (lf 13691347020)) (node (node (lf 24741897609229) (lf 1035951066443415604) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254830153938) (lf 1130514567479771162) (lf 135254830153938) (lf 135254830153938)) (lf 2105593) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 1026920777309929512) (lf 1138699) (lf 1138699)) (node (lf 12953559213) (lf 13691076684) (lf 12953559213) (lf 12953559213)) (node (lf 17114587355) (lf 7453232280287582666764) (lf 17114587355) (lf 17114587355)) (lf 3375445)) (node (node (lf 14563877015) (lf 7822239236948668891180) (lf 14563877015) (lf 14563877015)) (node (lf 8412670172896167501956) (lf 8412670170690432434248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7315742821) (lf 10201686040)) (node (node (lf 12013887651) (lf 1116992771199516724) (lf 12013887651) (lf 12013887651)) (node (lf 53331750395977) (lf 1026943867457142880) (lf 53331750395977) (lf 53331750395977)) (lf 17114800375) (lf 954875280517398604)) (node (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 1130496976098770982) (lf 66526426767385) (lf 66526426767385)) (lf 3383707) (lf 126454038577176))) (node (node (node (lf 918828891447050372) (lf 918839882200645672) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1144019320927797406) (lf 125359358771296) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321433) (lf 7010501419716539875348) (lf 15101321433) (lf 15101321433)) (lf 3490145)) (node (node (lf 981871590588432522) (lf 139649520484396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14564335817) (lf 8043735291414593568844) (lf 14564335817) (lf 14564335817)) (lf 1958065) (lf 94561490010123)) (node (node (lf 1026915284114751620) (lf 981890277923356724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12470404363979179180050) (lf 134702523580428) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 1040507) (lf 1026940571136852058)) (node (node (lf 8781505959783715651750) (lf 7822338321638029361206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9150593986187708924056) (lf 1130514568553513002) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3277079) (lf 8412634115505134338072)))) (node (node (node (node (lf 1597579) (lf 900814488306286632) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 1026920777712959542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 134704671424600) (lf 1810525) (lf 1810525)) (lf 3473717)) (node (node (lf 7748434236364146507923) (lf 1008926169741606952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 9371846814931498893376) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382180388) (lf 999900283486847014) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359091)) (node (node (lf 1302679) (lf 9150503889449974857772) (lf 1302679) (lf 1302679)) (node (lf 42336231399437) (lf 9371981929517390020684) (lf 42336231399437) (lf 42336231399437)) (lf 2007267) (lf 9329000500)) (node (node (lf 162730942472228) (lf 1144026463994478644) (lf 162730942472228) (lf 162730942472228)) (node (lf 102762974726246480931749908) (lf 1130507970141470742) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 14093884496544902529118) (lf 9150359763266782461976))) (node (node (node (lf 13221601413) (lf 119852807651368) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651826838) (lf 119860189937736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 1130534361910591562) (lf 1810637) (lf 1810637)) (lf 3211591)) (node (node (lf 12282175639) (lf 864785690750517292) (lf 12282175639) (lf 12282175639)) (node (lf 112713432342661) (lf 8486511185782886891584) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504023753) (lf 7969930296323065118788) (lf 15504023753) (lf 15504023753)) (lf 3441021)) (node (node (lf 1335331) (lf 1026915280154820652) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 1035944469642133588) (lf 5302214727) (lf 5302214727)) (lf 958565) (lf 14630871130)) (node (node (lf 11068532857727317475340) (lf 1035953265466703924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135254830153878) (lf 1130496975964553252) (lf 135254830153878) (lf 135254830153878)) (lf 2105537) (lf 8043600154838469885976))) (node (node (node (lf 614411) (lf 12885426216) (lf 614411) (lf 614411)) (node (lf 69823350956087) (lf 123159530176596) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587343) (lf 828759097855049740) (lf 17114587343) (lf 17114587343)) (lf 3490133)) (node (node (lf 12416393365) (lf 819749697295401004) (lf 12416393365) (lf 12416393365)) (node (lf 12027736546106338197510) (lf 981894677043822664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315693613) (lf 1008889888743620632)) (node (node (lf 29140078338083) (lf 13690830900) (lf 29140078338083) (lf 29140078338083)) (node (lf 114912858317001) (lf 9150621013826612281444) (lf 114912858317001) (lf 114912858317001)) (lf 2089207) (lf 112157300195339)) (node (node (lf 7449468967) (lf 139650191573046) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 101166210834470) (lf 16711885013) (lf 16711885013)) (lf 3162383) (lf 7379562404179991855128))) (node (node (node (lf 1695883) (lf 1026926274868150312) (lf 1695883) (lf 1695883)) (node (lf 21475369008) (lf 139653010145376) (lf 21475369008) (lf 21475369008)) (node (lf 6913040483) (lf 828753601907441700) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 1810587) (lf 8043645201829859950636) (lf 1810587) (lf 1810587)) (node (lf 1663051) (lf 954875278302806092) (lf 1663051) (lf 1663051)) (lf 17248690353) (lf 11543863340)) (node (node (lf 1368103) (lf 1116998268757737524) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 1130517865075179532) (lf 14295916691) (lf 14295916691)) (lf 2056411) (lf 125351439925259)) (node (node (lf 11879702701) (lf 918834386655871030) (lf 11879702701) (lf 11879702701)) (node (lf 51133398212635) (lf 1130534359763107882) (lf 51133398212635) (lf 51133398212635)) (lf 3195163) (lf 954846691000483864)))) (node (node (node (node (lf 873787397950750852) (lf 1008900880973791272) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11437512780695877238806) (lf 109964048269376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321749) (lf 138004682702958) (lf 6510321749) (lf 6510321749)) (lf 3522871)) (node (node (lf 46732801122309) (lf 1026943867054456872) (lf 46732801122309) (lf 46732801122309)) (node (lf 46734412161093) (lf 9150503900445091135552) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 855785096081817648) (lf 1892455) (lf 1892455)) (lf 3375481)) (node (node (lf 12819095707) (lf 8412670155297269645356) (lf 12819095707) (lf 12819095707)) (node (lf 100344827939109294114947140) (lf 8486484175180238897236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023651) (lf 12214951990)) (node (node (lf 783720904639398026) (lf 1035944469373550644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307415701) (lf 1130534358420930582) (lf 119311307415701) (lf 119311307415701)) (lf 140203773386943) (lf 900803493190074392))) (node (node (node (lf 188423) (lf 136347495333928) (lf 188423) (lf 188423)) (node (lf 136901614297241) (lf 13422641224) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 6272586616372495335436) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424585)) (node (node (lf 1253401) (lf 981879282806980652) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 9371972915721065496640) (lf 117111747289221) (lf 117111747289221)) (lf 1876169) (lf 3359103)) (node (node (lf 2886000675) (lf 9371981911925203976236) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 9150593986731289870426) (lf 7449862223) (lf 7449862223)) (lf 2007269) (lf 15435874315)) (node (node (lf 97318390243469) (lf 139646433312820) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 138001058660388) (lf 66526963769429) (lf 66526963769429)) (lf 3227907) (lf 9371765728147973521432))) (node (node (node (lf 1663115) (lf 14630469672) (lf 1663115) (lf 1663115)) (node (lf 140200686117023) (lf 136353669906516) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051161) (lf 936849886958714892) (lf 53332690051161) (lf 53332690051161)) (lf 3391835)) (node (node (lf 1777817) (lf 112161729380396) (lf 1777817) (lf 1777817)) (node (lf 48933703852103) (lf 9150593976835685220424) (lf 48933703852103) (lf 48933703852103)) (lf 13503516619794991923246) (lf 9328558120)) (node (node (lf 55528894308389) (lf 15301640244) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448521) (lf 1144040757645885542) (lf 14027448521) (lf 14027448521)) (lf 2023607) (lf 981901273039798283)) (node (node (lf 12819243183) (lf 8265006136212335362102) (lf 12819243183) (lf 12819243183)) (node (lf 15101272217) (lf 1130514568285077542) (lf 15101272217) (lf 15101272217)) (lf 3178773) (lf 864774698452910104))) (node (node (node (lf 113261375897738) (lf 1008918473160097832) (lf 113261375897738) (lf 113261375897738)) (node (lf 12953575609) (lf 139653278580836) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 7969786163542802956324) (lf 15369789635) (lf 15369789635)) (lf 3408231)) (node (node (lf 1220749) (lf 864785693569187884) (lf 1220749) (lf 1220749)) (node (lf 99740291179273090748661770) (lf 8412697194487219961932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974947) (lf 1116987274916986924)) (node (node (lf 56628540137507) (lf 1008916274136809524) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569875) (lf 1130485979774369812) (lf 14698569875) (lf 14698569875)) (lf 2105595) (lf 10200875032)) (node (node (lf 1466419) (lf 8265096208204882935862) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1130514568956166192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457321) (lf 8412724187497681911832))))))
set_option maxRecDepth 524288 in
private def p21719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79c0d3801d0aee0d241874d558d3a16fa34cc1ab11dd07666aa8c31066e30da0ebc69903ae07645ed469997ca075461545f18d6a1a6428840b38bf619a42f880b29b1b10e46c64d858aee15d46c2825714d9363e2bb8a249b1b02b46c44d8b97ee06ec5e64d898a3a149c1dc4d8780da071a695c33f1a5536162bb89ca9b0735ac5164d818bba06746bfc6690c0d06ee0a181ba9afb05b40b88143038935ee02c81bd034535e6142824c9a5f01746974d779a6e09da0ddc05d037606926bac1fb038935ce06b824c9adf01540ce4d3d8a6a34f26b6c1f304ed350e2c181c9038e076c0d3464b8c96188c2ea4d378d4618a2697c14903c6069a693c0350211336633485c4976307740c44b818aca2dfe2be86a10d6a1aca2ffc6170a2b1a542ff426997022dfc5c78269018b023c0628117017909a65c08b7f171e09a46b58a2d0b02145428e857f0a4e33645d9813314e60eb41d18bb114ba0f041df87d1150e03342b64cd98aee29a466c82691ad628b421d813314e52dfe0788b810b0214542938b7f07460f5c68782491ad92dfe3078b8116fe09a46b58a2d14ba258c04e812f0fa12e061348d6b145a04bc5c045678a6a0db41e3841b0acd2e160ee8d269703274c13482171ad628b46978b85176e2e025c2c0f11a5e2e143a2857714d233642ba811501de0064099818914e601f421d845b171934be4b187d10b0214542938099013a29741d183a707aa3492134cd2f1ade2eac60582691a86090a134c0ad04d2302c1f28d43048934be433857504ce35cc08f826f03d2077c6978d3717b22fe40c88bbe9a5f15d46974d3d8a86159269bcba91a6e34740798019001a34f40b54d4380b615dc08a8d4301dd197e35a865e9ae709fc5d446a38d4a1a8a6b8c5dd00e135be5d5860f172d35b65ca860f1751194635a86509ad7336412b89d29ad3308c19c8c2a9a1b016c6864d67823e09ba686c1a50346006403c8d208c1f047430746bf8d821afc6864d65819601126b1c34500fd2ede01780448247048c5db4d619aae338a5dbc22701792d9e5db8b6716d52ede0d981ad176d357e0688044815f00fc05745c1807e17026aec08500e1356e03d826e96cf06ac5b34003805e000a6accbdf094a30b22e8c6af0ba13316288857d198a1a5a699c5111a6619ca6abc5830b0200b401781089aab0ce419e8c2c9aa7176c0384d518d3a18e26a7c45b075d2f76020804317b9353614682d68c1f016c3074d43801a350a2f6c69d0bd9170603885db0b8217b40594d4b99aa13e22f4c6ad0bd135260168d47897601226a2c0bf0089350e09780449a6b03441da4225844a34dc60342259a8608942c181f10382079469a8c1e9a87350c01a8ce3183d350e1128d419a6e34f269fc6af0bed34f62c181c5039201740f28143034d34ee35686349a7318e41694d37823215d40ef828104d5089660f82251a6b15d408c827f04d5347608f8d208bc3023c05e422582ea2fdc11281df180e06ac5e681ad16fa00d4671427d8d5e1782112cd37183e09f46038119102634742ba816d179a06445f28d35044a09ba69bc1190aea09ac69ac8131a3a07a40ef8be5180e06440b68bcc9a671b0434b417580ba05d2675c05f19d5171e2e385fa9a631b0c343c6b50d0d183e2bb860e82eb07940d1416d82da003c0ba4d2f84fe099a696c05b0c1f024407741f583ea01c430786ad0bad34ae19d8c309a4f05040c44d1d9a3a15d4133827f183d347625f8d1d1a4e34a606f804a9a4f149428a803100661272692c0330091348e2a18d190b31173e35f85cf0d631ac42be4d1d9a3a09a2690c5771a3f016c0774cbd8a8632f268ec227183d09a6293851d0769099e134807904cd187e2d484e10b4517362a082b308660e822e5c5cd0c3d05362a083d70ad9052e0a5814d0a61159e1c986570ace172c3544d198d7e173c68c4d0d8a86343268dc6a10c271ad430945c98d46172431482729a331a7c2b14d17869a13e2688c205003d119e2be84671a221aca68ac5530a7a16cc11e856c8b37152c2cd46258c4a186e360861a9a27118c3288d118d6a19aa687c54106e20f6421a80a7074534362b7859a8c2b185413a85c90c51342e35f86c10c21342621a85909a0f083c0a3c57d028e1852682c20102fa086a329c6a50ca5340e2ba854f0b4517ce2e585f29a03193c32ec6c10cb933fe352861499fb07e403f4cc98a4a145c6644cfb84a216420cfc1e5033d33e6231866d8d461a943364cf78a96095c10d4cf38aea16b41278590800b33cc1da400381aa011a000c0050006000419982df05a602bc67ac63b0bdf1a442f74cf38236155c22d4cf180ee007a677c537092e33b62be8677028f1a9435b4145828a051c2984ceb868e0c3a070c56b01c20fba674c0df05e2011a673c34b00fd3396217832a99c703740224ce181be0bae175804681b303641f74cdf885e0cba66ec2f30091336e29e854f0ad933662ba8a8899af0bb402443b7876e14841d84cd180be0a3c6684cd5823611c41a1845a99a70b9c0234cd186420d041834ccf8afa09cc35986b50c4d333621b82530b21332e293851919930944663c4370b21331636086b09987079c0d14cc18a6a15942488cbf8d4219d635a867486bb0d7403f4cbd8aca166434f8cbb8d821afa65cc5350a8e159a1bbc37506ee007a2b1c5350ac5) (ReplayFast.packedGroup 6 0x1c461b8c350b2a06740ec8c10833b08944fd8c1080e301c40ce81d703b230720ebc5290a3a0fe46c28da704710676011819d03ea2f8c5fa860703ad07d601180b300e207d41fc8d9c833b30140ce83f903b227d20facd7b021a14a428e8c0717ca30f40208d2b07f227d46c280dd13f6085411c8bcd022e04e40c88135030211742fd86690cce10fa038c0b3004635ec08680530b0615fc138828700e22f7c5ff8c3513f601046958bc7032207d42eb8b74844b2f1c5ff85830aea2fbc0e0869880e315fc0118583050e076403841f5836602040fa41d980ba03744fd8045001e00b46a181a480e315fc0118583050e06740388bcf0c0e0892038c023016606740ec833900e2008c2fb81d680e30104011819d016635ec086805305f62dac040863900e107662c1857717ee30f44fd83f903822f340d588e2833b2f445f385dd03ad04fe1a184f8816702cc02e81e7034e003c09f819d087904fe059805d03ce069c2ba807b027e13a20cec023016601740f381a7001e01fc1a58ce31b4627d209fc00f1a8d02ce0868575027e01e403d84e9093e06745ef8bef022e02cc5cd419d8aea04fc03d807909d2045c08d8d490046067417d85dd03b106762c181c50a52147411c857717ce2f3c5fa8b9107f2085c4fa88d113f62d9a09fc0231af6043402985c117be2fbc020813f033a00b421ecce3182106765f78bff0b0615dc2ba81c516ea06b404088e3033a23bc30186af0bb201c421e8c3519aa30cc1998c2c8b83008c2bb85750b8233542ed85dd0c0f0bec2fbc02d19d215dc2ba8cd50a3a149c1d742fb804635ec08680530b0615dc0e28a0b035a020447186f311d60fe417d8be300e204fc6c045dd8aee15d466a85830a4e30141fc89f50e6e03744fd81c11772238c0d78b6d005a01bc07f804719a633a42e68b8717fa300c1c78a548bb715dc2ba8cd517ea0fe46b089f48baf00b467145c1804617042eb802d19c62f622ebcbd1179e2f842c18581038a0cac5b48315035a237a112c22517c517060118d7b021a014c2bb85750082075c1a5845b08de170401685d7027e17dc0d485db033a338c30386690bba30541988d5c8bef00b402c858100de04c419382ed85da011a2edcce317f1175e6bd810d00a62f9c5f88bf3010a2a022e0c34b0aee15d422d846f08ba01046bd85830b0207141958b630b8230045bb81ad11d6238c17c88de8b8301040868053066217045b68b79010a01c42ed869d0bee2dca2e0c331008204340298083062a01c42e088df0bae06b40d786ad17262ee432380cb00620d4416c804696c735ec086805317ce2dac5f88bf301022a0619880710bb62fb434e85f7851a0b7c69c41d7808235ec08681d9044a30e419881d6844b0764016822483af014c602808500e2176435785f701fe075c5c6422587f2338c4fa41d98b0616042bb81c5065607645058225180230e40d683f911c5282e2c181c50aee2db45bd83f911c62d9c4fa89fb8062338a4fac5830a5214742bf8231050e3612112c577062a237c52381ad07f230120ecc57716d62fd45f883f9062a291a0ebc08901cd061667483b2818f131c6c140b3842e02340ea8041027e02ca032c57713a6272c17c89c68047008c08d8d89022e008e540805d03b6008c03f84ef176a2e8c5d78bab1856160429485250a3a15d42588bad094a031c11c8b8f042e27d450e832b0b2a0d0c5d94023950206640328b7103762f040118bdb008213bc6b482251846014c02e81db034e04dc610828d094a031c5cb808d001216f435786371a99019627781d7150201740ed8c2b0a5214740ec80c7047206145cc806517be2e6c6198b7501061702032c58118560cac02e81db034606a40d3851d0a4a12c45ee8137033201944fd8a0b1ac22f62505c217173a365c5b149fb985606642ba89f516fa366c4fd8be093eb15dc4fa8a0a96fb15d42528c2f16e627ee18a89f709ba27ea4faca1b05f227d2032c053173e30ec5be8d8b1862023403241858a3a149c1dc80c78a3a2a0402e81db034e006461585830b0214a40c28231017a031c0844b99868601fa032c28d00460c540418065001235542e940d381a60eba0c2c00f1abd02ce0598184950314746d385271502302c6ab804501c60ed2540c51d09de149425885291b4e08e45408bdf173630dc6ac821713a12a066c784ef0a5214746d382391b122e641a18a80973315dc28e85750a4e116c1da83df07b60132540c577150236ac4e54a818a3a14942588a8117ca131c6b58bd9050a28b2540c21717322e7c6cf8a809b5716044e982f9138e0cac193802d19ad363e27785290a3a369c11c8beb179e2e4410b85250a3a2fb42588d8f13a1369e6ab8d648c732fbc5fb8339179e01042ed869d0c72369a6d4c0c70089369e5f6828d1b1e0b5a6d2c02d0089368e1fc8c1c8bcb1a442f24d9f9b3e2e7a6d0c0f316d5367e2638b909b1f2fdc2528bce9b0b36146c74d9d8aee15d46ce46418d5e1902185c05f061536762ca8a6c9b372f3c6158b6896e32dc46158bea984b15dc2ba8cd5184936662bb830f80be0c3a31ac2d30c6a1ab432383549b2f16040308315065615d45278a531b2b13745264d9383ba01fa5becbf718562df22e0c10d00a617026bdc1cf03aa2f422e0c08d042e1702540c4a5150130ae0ed8d7a844b08946154d9180ba)) (q (ReplayFast.packedGroup 6 0x1afe35f869e983b32fc2b24c1588f21252608c2a105f232d2603c53516fe32e2110c2430879086610c85030441301601c80aa9807188c2e14671805219c22f1c05d03ca01fa051c5e30145040e08281029803024c68f4bff890615742984bfd823e07941324bfb99fe18a25fcc47709212fde2d9859097e710b42c84bf1885a0e825f6c37307412f9629e8be497d718b43444be980da07225f3c211059f143424a42c5858a00441674be58b5e16425f1c037064a0a3c1634be1840218641064bdf8c3e170a5eec43b083211925edc42706e60e8a5b6c4cf16d92f463288675091e142c1c84bcf86e20f4c1d14bcd86e60e9a5e3c0b71783157c1dc4bb98abe08ca1d2c37107492ede15c83a8976710e42cb4bab8402095c10e4ba98b7e181c2654ba786e20e8a5d0c5b50b212e7e3308b9d8d4615925cdc371086a0e821ffc43b07fd2e5e30f86a90ac52e562a1856297270ad41974b8f83ca09aa5c6c6a10ac52e1e05483a688ff120423f801e970b0efc1c8829b065e0d342354b7d86f2103a5bdc1f700fd2de65bc849c96c7106c5b14b7989ce13940964b7789ce01fa5b9cd3704e904b6096807e96e315f427e856296db015c02a8b6696d32dfc2b14b6788f2132a5b1c36d08012a060f28d669417016403f49f5801a05aa360c30b061e0a3c66f46bd8a7e05c235dcc65094a318a226c44d06f2103235cc557095d1ade0198cd68d6b032405e46b386f21094220840c8207040c2c842f185e20132357c5b10b211ab622384728d4b10bc193429185220b1a34ec37107411a6e272849c8d330db41fe46978aae16ac223846e8d2b049405e4693883216f2348c4330b21039e08680e689ef13dc2c84685824e1a122e6c3d506e21732345c28905a508b612981c6845708b411585308d0b07b467346818636018a33cc0af0bde169233bc01d059119c61c780a28ccf199c13245e58bca1692278c4f10b2119be01880448cd3167c135466783da1272332c55709390236085808d015d196e67684948caf19741fe464d8afa18ac13a429185260a4429846458b4e336a31fc5ab0aae111c24e463981aa2eda11bc55f047108be1178523046d18d62b78cbc8c6715bc691459b8ade166a266c5710999132e2b884ca899315c426443ff8ae60ffa1fec57307f9124e29b8492892b14dc24a40e780a6039a0c0c0410301019e028806681d3014c07442ff80ae0bfa169c04305a50b5e02182d685ab010c16a41838082060a058c03f01610bf602b82fc80c7014403142118a760842107c53b041d084e29d8212872b14e41ca43998a720e621cbc539072d0e4e29c8392841b14ec10645658a6a15922cbc56f0b2d10062b984008ad314d42b443918a720e422ccc56f0b31125e29b8496891f14dc24744918a6e1242318c6a50c7d1876352861c8c5b1a9433b45c18d6a1702304c6b50c11168e34e85a28bc71a742f1456d8d5a15b2315c62d0c55186631686188c1b18b430646018c5a1802311c6710cdd188633886648c3f19c432b46078d2a1a2a301c6950d0117ee34a86448bef1a5433c45bb8d8216ea2fac6c10d09177631186328bb719a4349436f8d220dba2ecc6910cb5168635785a08b8b1abc318457d8d7a15f22e1c6bb0af91706359857c8b7f1ae42be45bd8d6e15f2288c69b0a2116ee34b851086df19341b740098b8a00222d2c5c30011168e2df80088b4316f4004456d8b7600220a6c551029913ae2ba861e833f01740cf430780be0c1a037c05900dd0c2602f8308861b017c18641a780ba069a0d0c05d0341068e02e81a2834b01740d244af8aea168a24ec5750b4111be2ba85a4874715041d1440f8aee103a208c5770821104e2bb8412881b15dc206443f8a7e12721d4c54107510e962a083a4874315041d043a78a820e9a21ec53d0ad910562bb841487f700cc67043f78b56164219cc02d1ac9033608b80cd01790cc612781c084d313ac2c84225822e032c05e41d9805a35120c2c45b06f2104a077c6690c41031e0178da880cb1ab42fa4023844a304401182251815008e011860f044a045407285290a3a08cc13480651a5e15dc02d80ef003206240f581d880cb008c294851d0c1e0894119857700b60454077800d01e616042ba8527018e01941958cd503090bee0048cd90bf50896011805b0aee0454077800d19c5031e0638b9483b32fa42638c1e818f085c5ec407182be3302011c0231ac2302a011c071004614a428e81d91ac2369c1198225018e307a112c1eb0a52147411984af031d07660ec85830afe358414340c7818e30420ecc0231a5e160c0ec82fb038e00b46b2822500890bee0ee85290a3a07f417d8285001e2ec40c58233019612ec02641d993f6076217dc28503ba14a428e8d650466351c0c742258a3a149c06f83b483b314a428e8031170a359411940718046355c697804501ba2fa2011c07100462e8c5d48ba70b0627ec0ec8ba1174a07040c881ab102507d602e8cc280e3008c2bb85750afe01c461182251a9607d2112cbdb17f615dc2ba81f502360d2c612845b08de309c2bb85750696116c22e808506620104610828d05be18d20facbdb18520fe46058bfb13f62f040c881d917f62f042c1857717d607040d5881c83af079c27440b380620122038c0b3004615fc2bb85751a9601c20cec3fb07ee3312038c0b30046) (q (ReplayFast.packedGroup 6 0x38ee1be80b91781025e05c837d012d38e6278832e9c6f00440b84e358a261642719c3bf07312fde29e8bf68cdb19b42b444cd88fa13742664e31972e0e4215bc2b7065d38be30c820e9c5b2dcc65c4e2b8d4634f2714c5350a722682713c11500fd37c60fd8df09c4b0b041974e238b821a8469e4e218936072270fc39918ca084a5d4c537175138762a7846e9c3729c426e8a76975315c42678ba89c330e4c70bc50f041d2ea623c8ba89c2315bc6d7c54316d12dfe5bf85689b23091460b4d89877a0efc4c249bf8ade15c44df4cc38836330a6afc5411abd1a0604186809ad3077c61143ff88320ffa31ac5350c6931be2168c6e982b037c6c44409824210225dac4371b5d2ebe2678c14975b155c6b44ba584ae166a5d1c05300ae2ebc5d68055174a34bc5d18d91176a149428e8e109c0b16b470240958242025266cc4d919b135862d48d609c2b00b40244c2f848230ba681c5a71a05384e1ea869c9c231294258873e9c1f15bc2b987709c1b0f9c2394e0b88820f6c2394e098eb20312703c3e706e62fc2702c25b1af5380e1f183b69c03057426b8bf89bff19d42fe4dfd803200340b84141828206326fdc52f04691ad614286b49bf30d2c093859f08b537de2ab8379089e0eba203c44f16f9075621683a2812b02542034181827207540c04df586e6103a6f9c485003d34662a18d189be316dc27c440b812a102c68f4409868e102422d4d518122048a35ac13503fa192621882531741088e04782230d690d46170831b004a020c19982891b0618dc6a885c50c920aa41e0835085db00cc1764def89aa123a6b2c54508ee35942b24ded89aa33026f5c4770aca1a8433a85f10af2123a6f4c435074d379e20d836d0721378620d836d1bc1346668c85968b8f026437341838b8e060a601cc0308d537960b5843e9bc710dc1964de18ca20e426efc5a90b21377604380ae9bb704440574cd1864233445ed82c69bb310d46e64dd788520caa6eac435174d374e29583a69ba30fbc6e7c4331b9b0dc41d34dcb886e0e9a6e4c6a70ad1371e29785230771346e2b28d1b041d371663584968d7f1afc69e4dc386e22fc265ec41b19793706281820e9b7f158c2dd869e9b7b11e426784909b7714ac28f83b49b7311dc2474db78c26084a6dac53f0b2136ce6b285689b63150c2cb4daf80da0cba17ec28d05f936b63508dab8c2608326d4c16109ae125a6d3c5b719f534ae26b8d2a9b4702741cc4d9f883e0e426cecc6b0419366e2d98c329b2f09cc363c62b0d8d363e309820e9b1710ac2c84d8985ea01326c2c52b0a5e054a6c1c28905ba0b4a175c03305d51a6e2d4869a9b030a3c1834d7b8ab212ba203c4071a3d0dee1bd82970a6111362148303089935d65b9856886bb0f6c1ae84729ad70d2414b83089ad3111c1e98371075d359e2df8607099135963508675091d358627085550939357e1b88d5d8abe14c26a3c4d51a8d3566017804a97cf0a8c5f383950a16143c24a8c6b041d2f9e32a86590bee18645f34d578a1a08426aac479091d353605b855f1a9532be2808503195d30e62ac825b1871352e1bc83b89a8f0a842474d458a0615926a1c1190bc534e6285838909291d662af83ae87fb106421d83fc8e7b094c03681c48e3f095c13a44c7990e32442638c988e0b161c067416f8b7a33fc10640cf819e1d2429a871f0dee1c1409987390eb205bc35085c1031315c43a2416f883e10643998c630e6d033e37b871f019e002c00a818909721d0425e873d02de1b8c0ae817d18ed33162a6847d198934de12a84eb8aaa13aa628c1b318a134ae0ae84969a4716cc0a64ce780be016c2158410831301d400a81888df710bc37d4ce38a22338630f839080270164009800b00b602ac0844cdb886e0caa10bc4d9042d1b5621286d499b3134437e4cd789b612ba669c0590016017400a8171038d31be1f383a098db1244635c5f70c2d161e1278586979f080410747598a8e159238ac55b07691c1626987448dcf10b45e740cf819e318236fc6df02b6058437346df8dbe057438a46fb80be01641b2832a8dcb11e424846d580be016c2218410842f134c3ac40cf819e01d400a81890e3e1c1402f824104a209fc0118133050a16cc29e8d0900b2004c005805d002a016c0558109082e10ac0e2816b19a61b943b086d50df602740ad8c6b18da085c6374cd384021b3c3998739013a083c6328cc3878232f61b6839298c7017c02d842718c532d621085bc995f0e4c64ec20f18cb186432c4c6386e6104a630c12f049130f602c805d038d30ee005801502d530e62d6846e986f0f942d78c32986b16fc2fb848e8e2f002c00a81708b0f016402e8d74882b017c02d8379089e105218cc6f109a61c5a0f1c61903c506c61bc8412819f03140098073017a033c68787330a721c7c02c805d019a04c439c841f0632162412986f718661d241df8cb918c2327460c86a10362170218cc05900b604242c3843708561cbc39b857306321d24619c55108790c6620f853900be01641df8cb918c232bc35083190b8130c65ef8390985f15441f285b30879078e35585648293078c0a4818a985b00dc0374151829e0544298456d808204e42b64c2b850a07f2614c309061e309e2148b7c984b15242cc4c23823201fa610c11b00fd307e08c81df05020992018c031008d) (ReplayFast.packedGroup 6 0x245674089149e7b14dc7364f3b87962b4a79cc4db08723a4279bc5351c213cd674c857c9e670d1c1854e639cc62e72193c2f705360c9a798c27d0c6d344e14f834f077a344c6f34f2f88562f92796c29f18613cae21b8be49e53108420f89889e0f15bc2b88b6099870d1c1844be18842388a5cbc09d1985181609d85a30c0a35ba58ec9311c212bf61e38cae95e310e42374aef9222388a2fdcafd15dd0c7e1b682f9077a0a7c1a78391063e17ec32a49938a8e264a466c8cd09b2134446b48cd93ee134c4664993972e379a490ccf90ac5243648684d909a22482486caf709a62432462cbe11326231211bc0b7046d2bbe578842108322bba578caf1083a2c726f0cde112613bfe2b88efe96e32dc430c820d0a12140c5b449319e0e1344269890e922324c426884d3122124c658584d912613c9e21d88f69e4b14241064d459a8a083256fcadf0fcd38c628785031c613c8e2a385451405389621b806b1c492b7e1e083c515bd3c8659683c915a9284e50983bd13d53c7e100854704352ab65568aa2937b15144de4f1d83e609ca6c4cd89130a26cc1de89a09b133c746c483c912f53c764bf83c313352ab61e48a8c900b27fc1e189e48ff3106c55647e7900a1f9c1de87f89d270c0c19349b1936226d44d98e931a313c6e2698e729c67107c7194d018836340278cc5430a8e151450e4f1787921e7a78ac3cf12fd3c4e21a80a7185a04224c9c4d913253c46210841913153c3e03981349e1b016c02c81089a0f14ec6834b478ae615c45a34b718d562dc25c3cb87065906860ed81a09e1714fc6ef49439286134426989189287250c26c8b1a9e130f341e48d0f0fd12c6658c84d109a6245a58cc94109b22c62783c92b09b22c0a200c36b0a1e1002782c15b04193c0e21a8b3f86e22cfa731cd3d1c461a7c65d8e4387e63aea6cbce5f04ae365a200ce63074d05ae0a2816a81cb0394200460b9c86182a780c15f10493bfe2b7857316913bf60ad8e849df7151c7394eb98ae63ae249ecd6512793be6147830c9d23169c7484ef79a7a3bd666086a10a1a36aa779c5031b39170e26a85c29de32e7c2b44eef81322e9a776cc6b17f13bae210841915fd3ba60b0815f103d2cfe1eb83a0961b2cfc20e841916192cfe59f842116093b9e2ae84850a613b960b0815f104d26964c6841d13493b8e29a8b7e9dc3058440e4edf8a6a2da276eccbf0ac53a9e0ae88329d3724d40ad88a2962f150c2a28b16975f0a6c04c8bae913f056c44f4baf9d362eba2cdc4cf1d4d0fa61f483a288bf095c716845f04ea1b1c2cd4edb96a2108458949378a7624da76cc1f3199d2bd658f841d15e93b5e592841d15f53b5626884cf15e53b4e48d841912393b4629d85c08b9317242b24d3189a634c2767c4db03e213e2766c15f17753b2e14d8c1d899e30746aa4ec983e209da698ce831a623aea763c4d70b813386670867a902b05840af88148c7b33b46aa45db8bb618f21c9c09d07253b1617b83fc9d870ef415183909d570d047554b078836108c5834ec18c5a18a275fc43108e52e765ce8e829d7b15147394ebb89ba15242cb4eb986da30c26dfc2011b7d3ade1528bd09d6b05746604eb382aa3302758c36317693abe20d841f13492bf620d8423083e2bf25a0c41b083e2d02657c09d195d3ab60368b849d570d941854ea9877e2832753c4d311f53a562178e949d4b36745fc416f8a7605ba64ec15b11190e6664e83989d47057c4144bb1801e2ec2750c4770a8a330274fc2010a9a16ea74ec3bf135d3a6e63582129d3318ac6b64e9786f21d62618c539186136b66d68cb89d2b0d942394e93936a13744d74e918a9e1272746cde51d193a3e2a285649d1b39fc1844e8b869a136c27c4b818a6a2e02744c3bf1ce53a1e0b08e8584020832740c4cf1d01379600e80111bc939fe03e8e7e9d0711f426e84c897c3134c26888ba961f16f43168dee926f2f842be4915926e135c26a8914926f24dc26c8b0e9d03134c26889129cff07f473c4de5852e0a3c6f24e7d887e0b1e25f82c69c330efc657ccaf1c3139ee26884cf161139e61a0834909f139de0af8bf89ceb13546b24e179c2e0e5a739c53b16d12f7e5ef8398907b20ec420883d09ba3092738c4cf0b8139be4fe82571649391e1b68e469cdb15c423c84cf1cd733b42484dad840236b26b3c57108f2133c6b3432188660c841a083a106ea0dcc1874e099c120eda734c3c9079a1f925c3c30f06b60cba15fc433057e2e1a733c5350a6e26e2732c5a71c3938b612b8e2c9ca3006400d81a700fa0c3a71cc07900f63942710c53f00da094c21b8e390b2213cc7104e638132083a108c20104210ad615a8bb49cc3027410746af8a7a1aba5b3c4cf16cd2e161df8b850ad1397e2a582570b313976094807e9c7314fc0368253086e38e25c2c4370d421aa432886231709396e2d6849c9cb3156c1d74e578ab612c2723c57108fa15142f88e469cab187c33d4e538692079c728c1a7003a0c3a715ce2b0d89393e1df83c315b938662b186a10c26194470c4e4d8a1e0e4a725c29b087d39266d685689c4715bc7114e478d4215925cec543173a1a22722c6a10ad137062e085bd0d4233fc6e085649c8733fc1094e418c2208325cfcdb70d410ff61b683fd0a862e7a71fc37d0a6138f62a7869a9a030db45b18d010721)))) (q (q (ReplayFast.packedGroup 6 0x2c741bc8874963b0de455949318bf624c2561c43508622b0c21b84171e422bbe29a8aab1dfe2bba561c431086e10d42158417126312cc5618bab163a2ab44bb859512612ab658c8a5f155a3ae45354c59993e31640d98c809f1707cc0cb407980f207f27c1cde5061d1a0601286809efb04bc3374f2782860692498c93115dd024608e8091017927d600c89f49a6304bc0264cb3851e007a498cd19087624c47114b1d975632cc5d58b1d1a613bfe1df890d1c452c7635f843b163939f6007801d1cf932ce6598a749a6334c45354ef183f60722714c7cb1a9f0efc3e34d3188763e2a68ec1e5034d33c67d388e3087638aa659c9111c2132c600e80190aee347c68e807b1b32008a4f5c295060d201640283c913d5329e30a820c975714ec714483d9a7a3bc434f86ab197618ac78e883c973b093459e4b699f3218d2480cf7d12012c965b98d3c8fcf2f1c3f34ac58a962eaa561caab158521ce439815b1e4e23e2561cb251dfe250c7718a8a87fb34f4355862b07fa38b46b6884287fb239447183fd11c12ace7c884391f060bdc7cc8d3d0d421a1c46d8a2b145a132623e84d30991233612b88cd13a62e744e8490192022acc5628d3115852d2e03c807d1a9d0dfe215837e967b329c658859519650dfe1bf80ed167a2d266618412967b10ac7c1840f061203b4678489d84ce05040f7889c965b03ac20749eb93c627941df89ea90eb284c3ac487390ea10ec4394aed8aba38ec2984ae195aa2bac5748ae1130e107c2b884d31d7a2bb227dcaab164a2cb427d850116922cf41b68b4a96933bfc2b48b690d42134c3288b3b1bce2d2276bced71f1f3e3c5174ed7978e3e4421c85951f4a3b5a7c8cf971f353b5e76b8f909f630dcc7c1419382b6064a7d7cbc71e43297c7908a74978f2f1c52b83c914693eb66188d9f89a62a1a58fcb2109ba2c7a5b0c5690d42194468c8b6114ae379c5314b618876367c52a4b2d9dfe2c945968b611f5a2cf2596c5350ad23ebc3504b25964a2cb27d7c651072217042698b3a9f5b134c6184e9b92ca056c43449bf8352250c29a85690d421aa431189b11d36056c4568463069e221a4d8c9bf136222b42e04e3f8abe38fa723c5351c8d3eae7d38d189f4714d478c8b689c7708147d14d119c7634446af4fa98abe02dc1da4fa791d213744754fa586f23e0a7d1c207003d3e861a183689f3f07ac0c54f9d86862aea79dc34b030a01e42744d9588422b7a595c11b02692b7e1a7846a95771d6405e83b6957310e47c147e795be1f9c79d8b2a956f2ae426e8ab692ef34f468c86a90c4622c470d84211b2a118a2e7c56f1f362b144bb8abb15862a7c29d8ebb084213442e74f9b9a323e6651684dd14553e5e69e86bf0d3e095c65d89d31d76274270dce1b14e536562b785431dbe22c41a784d1147d22c66ca8a4e915b107c2108afa863f134418f489d80fe03ac08d840e8acf22c444a88ad113a21043c2809d0a8a159a7cac43506ee007c05283a29e430ef45204bc787860efc51c4ac7821204a468f4aab958e2aac7904b55816e0eda556ca5f14a20a7c5204aa980da336a509cbc707dd281e5098a06952b2ab454a8aa9077a2aea556caad07860efc5484ac795da2cf41de8b5495570f0c1df8ae0952f2b1c54b83c315553b5e76b8b949f2729b46f38a609f23288c5ca86a10ca2379c5124f8f84ae27527c6c0bb17813e2e52f8a6b14a229d46898a4095672acc21d8aba9f13289420e8a209f0f18743624ed79dae1a8432889c91bce272a7c2c07b02692e4e21b8b929f0710ac2064f819d0a275a685cd0b1cbd3dfe2b58caa9efb289c5128a2307fa28c25d0c43117413dee1bf840e937b159469e89bc9c5738ac6d84ed784ae18ca583cb071dad3de62a18537183a0e2c7114301860233927bbc32b06031b041808cea9eeb3dd41e183c70f153dd648183cf0f192a3e55083c3151d3dce151863c872f082c1cb4695876a1a541d74f7192d23dbe23c8d469edb10c41598361075203fc19749ab932e10744d5419983320bdc2654235849a08d26b2c479099109b60ef826c9947095c1394c8585363592634c4471ac11ab62d586ac964710c45f2460d994631a40d98c84837318340dc4b05960a106c20e8af8960b2c8c2118b049ed70a846954b798b562de21acc35900fd3da621a83a29ecf10ec2324299855a0a62779cef3092137ce2ad85310907120c6f94f5789ae3d5a7adc5371eb53ad623c84cf1d693d966e484909ec7107c4444ef78a86135c0b08ef69eaf14dc0b085bd0c5a33fc109820d013214347ab83a69dc3133c7704f6187762e9a7afc3d5174d3d7630486269283135c26789409eb705845b84f598b5212ba6e4c5f71b9135ee2d48d7a8dcb1b942b44dbf8a8e36fa770c5630dcb32fc37246578cae19ca5a0c0991c992cb65a08b2c90ff21fc20e88969cc308047304baf82c22eba751c15f1dc12c9620f8419164939361eb8ba6975f3a8c4644b3f87ae2cfc5d78ba69a0f0f0404e85bd1a0e194c7264f57853612527aac41f1da5342e6858e849ea7029c1f583a28c17058430581b69ea308fc21e463d8ae218f2306c60d0cf93d3e20f841913313d361de82a31bcd3d2e63586e49b3b36743724f4988323cd27a3c27517f6083a7a2c17d09510d5e1ab807e9e8731b41064f4185362cfa79fc2a312f1) (q (ReplayFast.packedGroup 6 0x3c4c1cd8f851c12116c092800483630b0c158805b07763e5400c8d1f023a04841db40d98bf62bbc0d888ec812712cc29f80930b6a34c470a80d906ca337c67282af1cfe1b046cc8ba1088203d461440d98126036427d89430b6a34c47468a8b0d6614d41a489ab16fd0d265298a8514da107475e40eb81d623b20d9c373082603ec1d340d99a62024c2da8e8d01b223b435980eb94d6294420e80ea81b334c404985b51d1a03640d986b3069214d40f78f891c2106ce7d584391f62068e29a88eb11c6237c0d188e8834b14d447e88f711fe23cc0d1c4d11cc5036604985b51a62036474686b281b3036469881b3175606940d183498a86158c1a0c6ab0c5635b41a441a383de068c70840d981b206ce5828aac81b3024c69885b51d1a1acc2a185630d5618ac29a80d90a86158c350865111c2379c47141a591c2237c14f88dc81b303640d28d6d1461069670884d912ae13645ca86a10c2629140d28e310419036606c81a39446108c51040d9972a1a843098e1109b22a644b5886f1c623c12049c4b31a6203640498ac31c2a06cc2e7832d065e017c6f28341170e0dcc1d382bf014a068a2e7ca8b128613ec29a8a5316fe108453b44fb8ae22a2227ac57314d9036625980d889e311a4531841d1491132626c84d3149d11a620c8421148d03660498ac31c2a036415e832d1bca2e1c1b983fd857e01220d1c53f003e120421f81a309ea13b4793889c81b315bc69880d9061b23b458c8a2f14ea21a44b28a510a76108479a41b1961a03ae2b78a8712ca2944535853b05f206c2070cde5061903660d98093158603646318373074e026405280a901c20ff42348fb10872346429a856f01d511a629f82f71bca007c240843f03460554466883c87fb2b0c0d980931a6203641b983a701520294631857707fa3794661801f1566120468843fd9f6210e42e740e1958606cc0498d3101b20dcc1d380a9014a0264631853f1f5610e47d88de5003e120421f81a302aa2acc070863281d722c470d84d9084236ba06cc0eb01b10d2629a886710ca217c2698e6281d725dc29a80eb122229cc5318e6314e103ae075843b148d07be26c84d3153906ce04982c3009106964ab815b10b503ae29a84d917c1024e0498a8b01d6024c7838ac31c2a12cc0d2832d05ee23b45d58a5f14ea107c0d8ca8709a61ac42fa8e83150506960498f07053623b474d8bab14be29d420f8fad0a1e06941068964834b18646cf857c81d7024c0758a8a8283326c6288c7881d72eac049856f11da29045288a7509b20d3c2108c0281a7017c65940939586385429f85690d421944456809301a615dc075832b09e203d40d840eb8ad21a843098651115a024c06986a90c462b0c70a8141137e03ac53b41a38aee35720a0c5690d42184c0498651115a034c1bc8875137d034e5618e1501a60cb414d84fb1249034e5618e151bca2e1c14d8f92812722b42b486a90c4612cc5618e1510e6024c21c8d191f563e5c70d80d301d60cac1a68463083e296c26e8a5c81d710e402f8de501d60d3423440eb8aee14fc1978e2509323572069cd190a6a034c708846309a60d3452e8a691d8a0caa069c419083e2c7a049c0931f4a024c43988ad1a6212cc0d18ac31c2a0bdc1818349065e13b406981a51e4e339c1bc8b7d10ea03ac133814103de01fa0d2c5690d5618ac21f83fd0a56120450981a5099218342ca827311b606ac0d98c5491b7312c0d68c7a81a715a4350861301a605541bc88751b09034e21f852b0a3e01340698d4a869322b404984b31bca0bdc673857710e634c40d18e150a7e0b0424c849b069235741fe44c99906319c0d98ca087fb15a4350868704ce3e441228c5904ae16544e984c913a10d262bb8d5d1aea038612b88ca812721cc4568d3109662b0c70a8093065a0cac14d84ed164a095476b80e116aa2e72070c55f07de284c05b852f01c208ca06cccf111c9024e43988ad1a62068c5618e150a7e0bdc6f2830f170e01f403d8e7906921264135857f0b12036468f80931c7e0ff2439cd3109663e6c21c8e151a622b0c456887306f221d46c988db10ae056c4a948738ad21a8432886130966240417b832d06560a6c1a6892d10e63e6c5b4820d0b2a143c5b048738ad21aa431188731a323eac55b815b08c6107c438492d92da379c4b748ad896624c4456892d128623bc5708f7b0ad21a8429a89b09463216c211885c925b22b449884b31f3122b669889310ad212cc6f28309125a28c44778ae10d5618ac35486231ada228c456888681b3042406c8d73167924b66618b1d05ee24b2319c633107a3e9a496c5690d5618ac7c282751a9a2332492c9251bce24b2456c8ad15bd364e4a98dad1385361645a8e85119535de03a81fc993f08c411b824c8347068c0f88d770ad126fe4b388ef10d6056c7c041a3896634c45188c9f137e38540d184f51bad068e6988c9f137e068c64080791586385402f8de51b2615dc29f84f509e60cbc7128591093603d47d98eff081e361400f4fb388723e6a64fcc9f137f34c46408309096614d449885690d423e64477894315c23e9421c89b1936226fc5298b71084629827ccc9771ef710e47d24d5d9c76357277fc0ed1ef5068e0ed81a29abb0de46ae4c9f9a6232045618e151f0613d41954411830a1042184cde50611320603e81fc963b) (ReplayFast.packedGroup 6 0x2da60af8b9f1a792d9621a825110b52d8641e8c1d0cfa140c7174b579dba20f25a6c57b15bd0fde2ba83f6969715dc5344665889e199259ec2a510792c9665f8492913f0f6c35648018cea1e166d5850d09251b4e26a89be822f045c1dd820a8163021c05841178196045a0f1c54703c63a122edc839135a057446045339dd2227c497444589260b56286820c8417144c28c83b4822f045c16a83c7079a1114299804d1b4a14f4099820b049a2dbc1798c1306a2303a299c53f0a822c9c445815f1335111602685330da50b5616a84450bb51b4e022866f00662f0a2edc5410a7a297a299cda50cde2d941798bc906a22f1216ac53f0a7a1504099820b049a0e3c44989a1166619bc766420b8a7a04cc12682ed1819045e08b853d0fa5045e3ce81170a821f1a08bc3c30f862d2c08b8383071e082c25d8800822f0eec59286d3071a2d2c29981170f0a057c736880c822f0eec592811703960e3c59e83c307062d2c1058543087214f40998471049a30747158c13181e0ccc2ed82d4969714fc3e64b3d8a2614641d7435d89ae2bc208bc11706b91b4e2c586970c7e1ab40f681171ac5082e23b85450aca1b4c350820b0cea124a597cd33091d0d762c5858506ba01fa317cd3b0c5d043e0878ddc936711dc61a463d899e18f2274c54709d1115e22b869a888b14f41e0809d1365045e28985190236045c1d9435d888a0d72400c3bf078e2002592c0990b16163478649438052250a58fc54d1e8917fe2ff8192963b15041298d08960b05746de4295852a10141874af182c226fa577cf7f196d2b865e88b8c8cef003c33b4adf82be26fa561c433057a0e820f0c34b03c111662ab845908dd2aee1b88fa8956f15042bb84270b212ace21d8db0955b163c0e24377886a0dda037c02d00dd204e47388b502be204a4c9c3bf1325195e20d836d08f20a946f782f90cad1a961b286a483cf079c0d34a9d8b5a11cc2374a9788660ea2363c6c70e3d209e454883f02c2209a4dcc15b02ba26e2459c8b3129a056c46a48b382be05744594a85868e3602206c2f7081905ce0068a84803f00f400f82b102e52a3e02a8053187d2a1600d82c88bab17742ea40ab805e02aa518cb4d165e0efc5ab45db8bb6137a01fc03f0082087a0f5c1eb031d281e2138406937f26fc27f8ef2937f3bd42b249338a7636fa0b9c03d02e5247621683670b6a3832207c54509ba165a14bc52b081e104c14b8cc28f2315dc797478d923a1e441df878c8f2f248c49983c10f2d24761e683c712390dde1bb83a0936333ac1d7418d889e3e920a5c14b031904460888ddc93570cec6c149a5824e2e624bbc337051a0b4a4a1c28905ba0e3c1544931884e37d2496c25515e1249621084d51dbd243620f8e18920310842e043e9886a029c1f448db886a33ea466c379089e0ee2458ce5f1f0e33da360cdd3087d0bee75586c0830304e417d8180915b01b46f1489d899e3592439c4351ea5216e2ba8f0a907b133c6aa45cf8b4e173a070c42501c113ee2b784fa900b109c5f6474d8a76399a36bc57119891b4e29b8dea8d3b14dc76346338a722f7a306c41d0b79173e2a7849d03da38722b3cc170b210fb61f6843c89d32dcc2b2449b89ca2dda240c30308191126224869a83c30784610447384be097403f44099c9e2b441e48b28873700cc025434980b2017c196434180b6017c209432181720ed2186c52f17710b0678889a4855f106c211875283af106c75c416982d20f241e686d282d31b5c1e7874c81d71a846f0890c812720145034005800a094c70a86b7012605a407581310095059e08c8b8e81d7001470a82530d6e024c0b38d3101d606940b4843506ee0e9c0d8c0a71ab1069621a8f0d014e3c3a0d1cd410045061608480fb822a347a075c0eb016600141298e1501260b0402440eb816600141298e1500ea03662408e7c8127071c0e4843f03ee12040d34075838e07240fb81a6800b12cc00285b501260eec5618e1501b201d4545853f000a2b0c07d80eb00eb00142da809307762b0c70a807501b30d9423984411eed01d604980750a7e001456183bb034a04045d340759a6201d400285b501262a5c27d8e8d0d66250c29a8b070b82189c09882771eea07cc2b34075800a16d404983bb158634c470a807506ca33942398e7f08823e0a03ac00501260eec29f8075034a03640808bda81b334c406c8185034506965d08d250a4e2fc206cc1a503de14d47c48e2280eb14fc0028ac301f600140498d3100ea03640c2c3411a7903ee2bb8ba101ea03862208b7c81b304c47ba40758a6a2a3c0d281ef1c46106c20e8a98800b001404983bb1586385403a82bd065a0c841974075800a2b0c0498f2107762f1c15e869c800b024c0028aab15163c2453b400581260eec561800500ea2fb47d740758ade34c4186800501260eec5618bc706e62f6c053807501e2104a03ac2c305620dcc631857719861264207840907623444048400581260eec56180050d3a0362002c093000a038406c85830b12024c56180fb0932024c1dd8ac306e2343c5d380a505860ac4698809307762b0c24d81b1030a0da427c81d709d201d45a581eb1f2a148c0a9418580f235dc0c283b71a2202f20d8c07b190206c427c8f3b157506c603d8f9c81f70eec07d8ba6800b34c40498ac31c2a03640d883bb0212))) (q (ReplayFast.packedGroup 6 0x1cf40a181e5834e079c0f284ae81cb094c03688ad02120bdc072465789ae133c483442f83ae28ec51b8a4108361ab446e84d7085e2f1c4d9442f9476075c35688dd09ae28dc20d8365085e195c4d9cf5b12a91ab651b841b06da1ab47568a388d5b28dc20d8e0d12a9195e1dd86ac83af28cc51a81d70d2a28ec32b863d15ad195e15284d50846195c4d984b915cd075e0eb8a3296e70be462441d79476290451b8a35054a108c26a8a3f05f2075c70d8b728caf0a9417c86571e72312231ec2a5084618f270dc4db1c3538766928e449c3718fc5e349b3988626ca70cc07110b138462a785a7165a199a706cafd1c1304c43e14c438ae228fa119c2ad046503ee0368be903ee10dc0848c4306b62aa41818075003203ea6fdc289055137d610080991a3537ae26a860c8cdb16dc58e44658cda11925e6c4271799341e2688b808c1b15cc3064ae189aa2b82587c4d508ee2c3a63fc42d1c192ede0f28bb6973b31f42b58c7e8aa715ec70f43eb8aa60faa131c2631739320e6418473187d312641e85db97d62272299c5330bb5310e02d8e2684df06ac624426584ca396c13749eb80a2015c6214405880a0d1c4f543a987ce10b41d441718b56341a01ac03502e1379623b815f09251a462a086909bc726e44344baf975e2104464c15d02be23226f0c0330599375e1bc83b29b3312bc0f0846e90ab213442a83bf109106e626b81f302ba06e2090c121068e348400d8d9896b72d6c58884d912712d6e26b84d5122d25064a0893909a62d6a689c43b1a251896312827498cb319465e4dd38a6e18f2061c3cb0185370629a8dc09b1f140c6c7482f905e290a6dfc5350c7924b623a8e4a8cd719ac3138275125a11926d8c4390d8d36be2ab844708de0464333452180b2070a0f4c30d03d21482683c46f1a0e1ab26c8cd910dcd309665d8c249b03057c6c04dab948a0efc5244d9f8b1e0a5c21f4d9d8882358a08fc44f140e155c237811f0ccd2e7e5cf8a7e9b270bcc27c4d9181e203825dbc5230a3614a42978bb69a4b13546924c4b8ab6312a6c5c41f1d850dfe00c837e9a5b0f9c7b642fd866e0bf2345c3330d150cc60fd833095770f6455d41118182044222bc55708ad2a3e0288a8e823b04746964d85899e3de2671c53919c536062678d9c844316bc1104b718a762dc21bfc00d06fd182e26b860a9a27107c68941b3885606ca6bac24f1de135ce22e8f54863f106c18f4d67840a3b9a290c5211bf5359605480a50905358e2da8e94831f07a40c74ae188420a941df8ae080770f5c01d814c820304047264d518aa2113c2038e651aa2352a10dc61d04350fae1f58f50817b16b405e4d5d89c238126abc14303cd1a6e229869a9aab10d47094d4784b60a1a55bc2510b6e2ada699c25317c9349e7008ec11ad92fa61298be882a7061c0a94d2588463ada68cc4231e59344629a8e229a1311dc58f4d07868a2f12678c55716f133b629b847709aa33b46a34ceb88ee351a673c5b51d7d2fce2a08bf297c3093c2db8be099bf03740264bf1899e135c47f46958a6e14e4567443d890a069a149c4bf000908ce21983a0845f0ed40478694844715dc6c541ad8aa608fc1f285af0879048e2a98d15047a30e4702825b09720eb4119822f040a3e7a064c47717e102f60d6846e80770dc45d383a100760b2400d8293051e0ebc1da81250192048c05e82230046357a312c625043533162a38b80832b17f40ca449182be12421cbc6510a760e5c2f845d5804a0aa42ea8062892314ec2df857d0bee18642484cc389ae058433a861309230b542484cbf883e3a2265bc41f0a76341a659c23f18670f946194ca195be216264dc4cf1ee5320e2398b9d093506b62d6828703c212ba030c061035a050263dc97918f30a944bd46678cce11ba633c0391a4d31662de8505091d31562d7814c98a313542688b5c98970f8c1da4c3f8aae3d62614c15f0fe2084a611c3bf1dbd06e60dc8490824f049c2754c218cea184c6ab849097e716d45f94c0389aa133c5814bfb934e20dc45f8e0113512fc61528dee97db141466047f198d6124a3f6c7eb0fda0efc3f84be183f60a1a5efc3730a862f6c1d383bb05362d5a561c3711585051e0a38efc97a3095c78e4bc985363ac228fc52d0a3e08c25e2c1ed18452f0e3d787d504ae1f02069c03701a51a2e16d868a976f05440d34bb19762012214ac34705292e9678e8bfb1e0904fe2d4807f093604fc34d420b8ae2082a48cc4d709aa24625d0c3c7079a2c9a5cfca2904ae273a3cbcf8f151511462288b2c8f1b1e343cb4b2d88562cb25cec5a908b1082e2b98a68816b14f40fd80b501ba093205ac0b5182a305a05ac20b016a150406a80aa9713082c60b464b8a7a3642105c117171102d6006804500920bd405a820a86a7192c1a94b99800e0b4a5cac94b11a605845064a85871e0b743f1482f84ae2712201c82f102a21da191c32308062a125bfc4cf09ae1bf23b9c00b002a05c43b0470d8e1e1c3420c86fb0e211dbe37d8b7d0ee610643b74b7d88660af41a443f788620fda3b5c42d07ce2eda3aac5730e6d1d4e3b5875508321d4a3b5c41d08421daa386c70f083a1c323b0c05900ba08b23a7c3e703a90abe1578761083a1d3a363c6c71749104615c8e1280e715dc03b807300be016c2084b738a6e359a5b7c431113d) (q (ReplayFast.packedGroup 6 0x1f74730897287eb10c451a436f8ae233142a385630d3e186c35086870c2619d441e8dbd12b23a1c015411f8a8e158c355862b0d42184c1b7895f0ae2151c5e780990dce047c78d88e6823f370c13a811f173d0dbe21a85470ac61a8433a8571099e20f46a58cc5053620bc4ae841908be259c4ad811f8b52047a015c02b16da11e42b8854704022f3c0ac8933007e0a2c04580090b4a35fc1b783f5113a2d9c0e98d6e96af133c5ab4e2b929228041ae88ce9c3300ec56a4b579dc211e45ab8dad82aa316614d819897db10846624401998a105c200448b899223aa200cdad0536122c2004a358aae38620b8c55702e127ae1df8a3481f7094c07d437f89fa2fb200dc01b06fd160e02989ea805f00342c185810aee00b40178184970b107c5c241818a6e3162020c0410301308e20f8c2297db15e45f6406183e201823b7cc630edd22b629d8e9e833330fc0cc88ac9a9715a435086130cea15c423c8d4b10792a3654683c707861f5a546c7d9079e2a32713c20b0bf63b8a3f5c2a305421faa712c7531dc51fee1e183cf0ff516ee29a8479183a0e142dd4e23966a107c5a84e1f9402107c5064dc394de10645324daf94c6295420c8a56995f16ac6d740e5853603924ffc3e71b85252e6b987b9129632bc4ff4e1d885a156a70dc9af083e267a4c8c9910846267a70cc3db02e135ce6b983bf079a1ed21a2c94b077e2522132c343068a0992708ca590846292a706cab5083e2a926f9c4511b4f113c3334d738f720f1c4ff4af1930a2bc4584480b96720f1c4054b5396720efc5a94d519d3a267a5d0ca0f077e280a3ffcba10ffd33ee21a8d0f0ab7156c1ea8371045e3d7a678c53f1b4d2fc6794899b0846263246bc8d713e2108c4ff48d78842107c4f748d597e2235426788d697e3134c26b8a168b372fc42cd8abc995b2eb4002485b90b6001247ecac109a623f2655c4211df512762a0849c995329bc2108a4a8a031404283839099470f3c1e187f4990715c44754c5f9ae63b4c20d892698bb10d4208426184c2139c6bd45b9886216e467d440d9d0610e420643218abe0c8262ace3b1abd31461ec8ac2989315840024c1986b601fa58ac4d5099e2c523ffc7ff077e1fd2155c2ab1f2924962a1856f1249301e26a8900971b10942c84b6f86ce2dba579c37107712bc62118b2688a30de42284ae59d4620da571c5410a6216041d14adb8a8215dc1b9853086bf0d7c03f4acb98a22c4a564cda50459290e5218acb15c52a4e21a852b1aca0e8a01ac1c1006a0712531c41b083e298a03cc0b500f1290e56584d1159128ce1e383c30f3d24862a1841908762482503cc39069638120b8c44702e1279e2208e9682e316ac0b849e3883e2bf24c2c421083e2bca4becc191ce525a62b7857116b924262b88a7a920b397c7678ca291e301a416447818f02290246dc29b105f0f4c6e147818f0228ec51f8479099e150c46d47818076290a34aca39084228ca0ebc9e3078e1ec2072c43701c903d64178a1e8077075c21a85a90f0215d407a86950a9e00ea439c53718691e0607a85a903ae21cc1f58781084e354462a4781971a28ec3c08a1f0cae14dc6218a3910b223747a48a3690e7075c07a8c5506e221cc12148758b5221d246dce1912a921d62a088da81eb03d42d481d70a8215d446d40f581ea29023f0c4eb09851e2e2ba85a9163903d662480f48f0316a40eb8575163903d607a85a903ae15d43f2879f10ea1e2c3c084d50fc2094c348478195be1e0243ac79f06ba1f9207acb8d10ea075c51d8a410b5215d458e88dd0af62bc42d4857512fa320c50380f50d2121d65c685a903ae15d458e896911e215d40eb85a9163a10d405f890918ba0dc443a8904921315d40eb85a9163a1d3462189e70afa170430c86a119722424743898493cf310c6038ae491e315d40eb85a9163a23c44b4c657147523c62ba81d70b522c7421a80bf11e231741b88905079a28e2482cc4312123d5c4c248f183ae1d344f385750b522c7421a8c430aae0dc447889051eae3b8c4c248f1988623c47ab8968920b310c678890493cf16a46218a9313ce2b6c2ac8cf0893b0dc46f9417182e2127262ecae51cd22b6a62dc5ad05023662418c83118ba0c541898c5a98bb32a418d8c5c9063317c65683171955205e40b88309bdf0a6c1d24d879d0a35ae0aa8ca09a970a6c200c401126533c62e0866a902f058440b4ca19d922fa24bec97f083225f2641c97f084225e2372c6e512c52b1e129806d158d312668781d6987f094c6c34b8d975a075a573c45719052b3e12a8c3e90eb310c6624407854a1f820ebc87503ae2b3c2ba887503ae10ac5738f2b01ea101a573c5750a9e14f42d48379089e19940c68e651c2235ac1158d4a90eb21d40eb8a9d8aae113c20a845715392b2e26a84cf159521d62d481d715ce0de42ab844f165a21d43334ae795a6075a56bc55916f12b4e36a844319e12b3e128857508562fda280cc310a023b7a51ac423054a2b8427f850119c237ba4d9cd251719241e1e38e1c8d2b0944795442f82be11dc1008e9f1c81075e51a842f0a7a075c2d486950aea33346218a3b146e237425c841b09ae28f42de862d1c022162481ca3b1482237426b8ca112a910be2178acf15a6241c481835d12f512362468e48920f075c356c5a90aea333428980b517d2) (ReplayFast.packedGroup 6 0x21c44b640f583aa03d4061854700e20eec2b08535086a1b442b286a10d46184c656876b057234b404c8805179e1e94462860d0f41075607a80710a8e15943508613077610d45d3809903aa2f3c3d441d582b21e7207ac0c300e215841e783cd01ea17cc2b883bb1586244451c8411082e331207ac54703aa159434f8cbb0d42184c33a8071079e03d44178bad0dce0a6c04c883d179e26044dd8e1d1cbe13744db40f581ea01c20eac071079a030c2a385650d4207542a385650d42184c33a882f0dce0a6c04c883d179e25ca0eac61311f22ad20acc5470aca1a843098bcf03c61a7c30d8201007e056207ac3cd0ae2178420b84331cf63312061c2530a8e01c41dd82470aca1a7c65d80f5018607542188013071a1e8c0b88a330f5a397c26e84bb0f550e36038824701ea030c0ea85470aca1aac315869f0c361a84309825304023a145e78d87007e05642f2853f07ee1f1c3e287d5071a134468845e58ae21fd43f7838d09a233120acc0270aca1a8434385710a6a11e45b68c1d02b217c4045828b0bca19c20eac1d507b71e8c1df87a683ab151c2b286ab0c561a8430985710ac22f3c6c387ed09a233141c684210fe5030e2a385650d42184c1dd8561086a1b440ea80c307b61ea20eac541179e02640ea85270c911b462a385650d4219d41dd86d10f4e0f241b8879f07420ae414d883d0f511b462a385650d42184c1dd878081eb151c12385650d3e186c350861300e20f1c07a80c1079a0f1c52b40c192b20f1c5e780c1158a32bc53040f580e20f3c2a382470aca1a8430982530a8210d436887d707ee317407a84e88faf0f341e783bb082225fc3c0ceef179d1b4621a8071079e15842f088470f0117861e685470aca1a84309867507760dc45d383a101320a6c5e7883d1359091e2b0824700e2178436887d70fb22a341df87db07ea099c5e18c09181619223ebc561048e151c3eb85410f1619241338bc318151f5e21a87db07921f5c2088d551d961f722f0c071078e288c03883cd079e158421a88450bc210d4129884710b5211603883cf0ac21e044238844909b08044a948479a5a15043c58649123a099c2bb8f330045211603883cd144d17862088a908187236c60e407180e2274c03880c30fa117261b68993125a24ca061c0c30a8e158c350861300e2258c1f3c8671dfa23aa061c07112c60f9c2a385630d5618ac35486230d42184c03885611b0e3984061824b0bc212fc1ed8b2915a2365457b40c38a8e158c350861307ce398403885610496030c59883d31121030e2a385630d42184c355862b1b0e094c34f861b0f16030c42285c907a6095c5ae4845915e2284453892511050f9e2a385630d42184c038887b07ce23fc77e896287cf01c42a385630d42184c2b083e7157a0f6c4b18e61154d0f9e038887b0a8e158c350861312c60f4e0af8e8480e301c43d783d300e20f9a421c4d31195192e74c86aa87cf270c42185690d5618ac6b688ca87a70f9c2b486a90c4601c42b0824b0bc20f6c32583d309a2252c235834d056a251c57e89ee856b094c21b82b510b50f4e2b0807107ce092c2f083db07a6192e129841711ae216c1b182b487cf1584125807107ce251445b89ce87cf15a435086870cea15c429a884f099e11e47b2883d02aa0a6c2e08199108e3dbc2108d25108a213442483e70c9522de23c84cf02be3d922e4c5471d0a17240c88f1e90e33bf4438486d91b620f22f9c4bf1959178621882530c960bd442d40a58152029423f45a583e213bc567827280e301c425f804c88030364081807487b7094c175c435023f12fc42d40c3885a2fcc2f082eb183501c6061895f023e030c03885470ac61aac315869f19761a8430985611d0a0f6c20085b50b4a0d9448285f31a962cd22f9c6fb18d20fd426145a58a8e15c47408e111ce5100629987cd13c629621edc5711b0e384477d84d11daa39843f7436f930a2c9a08fc0c312be030c03885470ac61aac31586a10c2615c45e780990dce047c3c58d8706de3bec268871f16250dbe7168eda8187151c2b186a10cea36f426780710d5618ac34f8cbb0ae2030c01583db1dc60dbc4d9841f12ae14cc6b783650b6a20b448288c887b7030c01585470ac61a843438b5712b226cc4ab40c38a8e158c3508675107a0a6c26780710d0e184c2b88371105e10046aa8de9023e02645ab878b07b6030c3d08f6f0f3d030e35485f3018638b44c343db92fe3dbc4c6402b8a8e158c35086751b7a20f434384cf0d3e186c30985711ce63a1c51a802a87a715c477140718ac2092c03885a5154a0f6c54d84d107a50f6e1b885cd057e012a1e9c561049601c42a385630d4219d430988b704a60f4c55a89730ae232aa038c5470ac61a8433a8613116e1a1c26784791b7a20f40aa829b033201c432583db10d9192e3258c1b0c9101c641e829b08f2133c2a3886d1aaa35fc038897112d62b844b64d7f90e226cc437486d88f2133c43680711ee225aa436c86f1ede21b245bc8b710ee23ec77e8972916f36f440ac8150806057445b45e197e6149c1d38c6f1ab10ec622884410bc20ec25cac41f17290f4e5f983d3183523ce26888f28ff33b7c61187f89adf151c51a8571184632bc4ae4d4b9376398440448f992e23a1c47c4a35899e32e434f85710a8e08042dd8e728b4b151c2b186a10c26))))) (q (q (q (ReplayFast.packedGroup 6 0x1c46878e1f1c5611e45ca8f6487eb024c2bd836f005601c42b083f51a1e387c1a28adf10a90fd668785690d421a1c33a857b1c3e11e47b2811f9b5a20f2049c40908220dbc01585710ac2047c1fa88d309a63b8c5c080930a8a12dc5d0411f8822102401585710ac2047c22f8ee31702024c1df84b71e45117e0158842823f094c204836f0ac2047a204c411005615c42b0840907ce0d14267849110a91026208836f005615c429a85690d421aac30985c10c56133c46a89e1141a253450080c30a1e35ac106436f805601c422f836f0ae200ac2088501081213440158b810a8a12cc5d04501805615c477184d1138d0dbe015807106de117e68788d6881327bc1df89f087cf3aa4500436f80560dbc2b885610a6a10442de86a30aca3b8c2a2809309762e821b7c4cf09a227ca015c02b06de258c2a385650d42184c1f341818aca1a84351867503010dbe01585470b12159435086ab0c2618ac1b78d8712c50dbe1b7802b149e00ac53984090af21784038802b0ac2258c0f181550b92117c534842b0ab5102601580711a1e179459484230bc2140425f84088bcb01c4687802b084229741df85018a8e15943508651005601c42b089631df6140414f8c4307c609144be45e18056293c0388d0f0056151c2b286a10cea1a8c2f08b4f1652135415284230301178601585e109aa29ea2f0c0711a1e00ac2f083bf14b9178621080710056151c2e48ae1121239cc4b145c99a1e29722c4c02b1459117e1df85c8856b32f46f3809901c900ae22f8071056a00ac2a385710ac204c408f84bf0bc216240028523096617945318b8109a623922f2c5470ae2308c26988b5040223a472388e28bc3117c03882b500563144098854714ae15c42b0811f097e162400285230bc22e0426988e08bc3106452a445f856a00ac1fac561089900ae2f0802b099e075626988e6805701c40988d0f0a8e15c466283f5184629bc2a381d5005605621fac0710262343c1fa8a5708be106453085a90a4629522f0c2b507ea151c2b286ab0c561a843098d8712be133c2b286a10d0e19d4274c479183a36b46de43f580e20ad42748c5107ea158425f8131023e001454a85890966148c42685710a8e17843fc84d311fa391c47b45e18ae223d45518aa109a6106466245238aae37ca274c3f50b3615c42a380711a1e04c42b2884d17021a7c70685bb14450fd62b083f5056a1136129811f886e047a1fac2b500e2151c687813107ea1594350844d156a2abc552836d0185113634386750ac22d5c41e8bc915290fd61298cd30a8e11442268b7b17d205542b286a10cea184c6de8e8512e50ad615a836f826201c215ac36f00e2343c1fa8a57056a36aa1facdab0ae213445f6436f80e2343c1fa85710ac20dbc2748523198a389c20b855b88a212fc42d80050b12155c6d3452389a6237a274c57109a20ad4662842114ad0dbe48a84e906dd0fd603883f504a632e434f85710a8e158425f885b082e10ac76f84d112ae12cc6878571148a2934523847d06da22b21fac0711a1e0dbc1fa84e9856a15c42a38cc518462fc40158b08856b15c415a436f8ae23b546628bf100560dba216c76100fd1046687807083ab15c426781d518390fd626783f389a2292a1d8cb6d113a2d9c0e9860483cf148c0f38bb7095d0e3626888de8717163c36042b998c61d4a15ac4d108463312123c8bd083e23020ebc421148907561c58b8082b3256420f895c81eb15c423c8b2e81c315c429a8e70818701b45c240c186e62d24498407180e2030406187bd079e0f1c1e689e9140a28442e6842d105e38744fb84110536286c73a8a1681870304038854701c21f7c2b286ab0c56030c3fb83bf100603d438f880c81eb1a5c12a84e881c301c41e683c7079e03040618aa715a21d9459483f51676095c27440c380e203042a383bb06e210d41d18df512c5030603880c1018603d40ac87bb0f6a0f0c3d88d730d960fd43df80e11a221ed41e187b11ae6158426984d10f0e0ad43d940e18836108c3db87b301c20d840798b9282b3030c060807101ea1ed41e187b11ae61b2c1fa8d850f7d03d606080c30ae201c41dd80f515861ecc26883bb15861ecc1b88435174e10443cd80990f6237041e4841d0f720ec43db40f58182030c03883bb0f760dc421a8ba7074205643cd40c380e20f341e383cf0182158406180f51ae6075c0ea824709a6134446789ef056b0d9c15a42478e460fd45048d11048e12dc50142479a7a1a7c65d86a10d0e13747418ebb0c6a0bdc1f986b31cdd075606080711ae61c8c1fa8a091402133c6888a0112922d3442440f580e203041e7843501ea10444e240f580e20eec21a80c1079e0f3407a8ba7013220bc14d8bad139e30745b0854312a1056604c829b16c103d650689e5099e156c7098c85141d030e39089d913b6277c1fa8cfb1aaa3c6414d82b9183a2782060c0c101ea030c2a3807103aa159434f86ab197618ac7148159048e32bc5e18f1d0efd091e7ba86c907ea1e6472f84dd096e1e520acc071018603d40608e290a8e159435086750ae2056412384d3198a0e2c41e87cc848f3dd4364879307ea36143cc415980e203d406087f502b21e8a0eac7c1018303d40ea8071078e0f3452b85470aca1a7c30d86a10c260f1c06041d580e20f1c07a80c30a8e23d42b286a10c26) (q (ReplayFast.packedGroup 6 0x53c0f340a7884e029a075c5b501d50dd62ba887482a712140a9423386ea08ca212c437158d10062138bde871b155c466435f8a7610ba0f7c1ef06be281c130838d025610b21c6c0a503de0d7c5038e0509b635740978133080210941c6826316ed0e3648a838d15be1b8a1c6c6f112c61b7c1c644258416029448a8a6f1dd63b8c5c083cd0d651006128812b08562ddc631801286bf02940f785ad0ac210040fd8587027f0a1c12f825d093604fc1af85550985101e3828ae6880307bc1fbc0cf15cd0f9e1f38ee2871b117c4ab82f912b50e2e1dd8dee86ff294c1bf889513d6228a1bfc4d515bd0d16211834486df133c26a888307a627da1a2c4d51da10c9e6d28d748587228444189eb11210ac6436896285232acc745892083df07bc6ba812f1b4907be052838b03de0a44203835d15be20a2148c0a5071607bc2038841132e232409989b508420dfc3198b8083df0e2c0f782b11dee237c05281331dee0b0c148881e8587029448a8d3d0d4219d40af8c21092e026414d8dd885630e2c161813309ae34f4350856f0a6a0ac469e86a105d719d45828962858734f4351856f0a6a22ec26a8133196a23020f7cd3d0d4215bc1c580a505d63bdc16181ef06890b0e77b82c309aa237a175c36f064e34f4350867509ae05741758e010ade1a7425d899086df34f435086750a8622ec45e84d502660dba1c5c0a50716101c4dd88ab1276056c0998b511db62dc41e6812f10110e2e052856f0a860e2c26483f7170232a4052838d1a7a1a8430986a3014a14d420088810c1a364444c43f7899204cc4c783f7135910060ad85c704250e362648e111a210e2e4898133125e108448a8d1086df2b841528533092d0d9e6358da8864f07bc2b78d3d0d4219d419383451dee20d44198b3d12c50d1640c880f1036108c768432791022234211848a86430a941508e1885d719d4661849705d63cfc4c442eb9ed631e2161cadf1a2222f421188ba85631e9c41c42918842122a143c25118c20a1a0f7c79f0f3505a6128822281d70d9c2128e0a81b3094c1b740a5896612fc62485750a7e16a40528253163a1002052c38d18921564362856101b20bac075820b02d210fc1c580a501320ae410b87a503dd05a61c68c4901b21b142ba829105620eec0b4832085630b0c1588c490d8a0e340f78e3b0aea1262148cd0f01b107be10b87b081d7006c631832708fe1b4456d82b11c750366362834518920e34130856101b20a443f383ef08c603ac21f818b049a14ac28f87590872167c0f740eb8ac21f9c14d80ea88c71584362829107de37dc624429181b21b141a28c49071a098436a8291087e062c296852b016e08dc6dd8bc10b3e0eec21c81ef8bf616a42b48e270d521aac48881ef0c4618ac23185a51a2d0a4636a86c518920e3429f829b01d609842ac857507763ea422b852f0f5a0a42075c56901d6389a3d6c00b1cb91b56624838d0ab21a6c184818c8d8b1b5421886c50f511b561c687a902620fd4005804688871b542218b788f4b37045c085450f4907be0f788f311fd029629580a51bd10d1625f87ac86430dc419082c305620d123d6c38d18921eb42778e04830b10d400680a903091ec663181891c49054e10281528f5b15841c687ad04a216dc6a380048f5b0e3411d804c8f57096c2ac80bc8f4f240441946059a1e3c5c3d343f7884234421c6c02b071a14fc3d48cf3020a35d21c6c02b071a09442b082ea871b12cc3d583f70bf6082c1c686048f5710ac015857719e11ea62b0829287ef15841fb825100551b0621a843f014a1b021fbc53f07ee0a4a3d2c983079226ba3d1c55f0a620ed411380228b1316d42c447a18ff62b541e387e8893312646af479f89aa135c40c44c994961364473448b8a8615bc69e8b810d421e6c34e84d510310e3624584c907191e6e41084d911011e6640f841f10351e5612a8d7a8f27294417c8a6a802b005400b84868f0f15d46ef41b59eba06d23c0c3cd1a9d1c7e38f887e8c0b1814771476b86c6130a3b2c57502a20792302c60517011d861e387ca8ea705742ad4723942e281450889eb13ed1c861528b0e86bf097412f835f1be11c7e20c842110f90d661ac8ce48cb714dc32d46d19b3e10fc02d847e8d9715c454341f583ea05d425746c9823211ba22ac45516590f7e22383de8d8b0d9c44f46b38a8a201a1efc3df16a9101e48c84068d2f2bd420d8423160118ce27f855a8c0b15142a38ba08be7107c53745e5944e107c51145e18846295a203cb1309b224ea1d6c7e3080e1f92048c091075a24c21f3ccc507cd176e2df8633186217dc69c421b8a96166410d86c48b9317242ed8b32842f085c66c86f88bb70a7c1518b108b930a841518af88b1315dc5c6455b8a6e39aa285c435086e0b12196c4330659140612e813e88bf176c6de444180fa356a209c537193510462fe8196881314e42df85f70546123c2858c3087eb111c56b436f8aee10ac6da434588fe3152193c2c301522f32180c6750d0e20f4193889c81830d941808d62814f0dcc060828f082501c62bd8e831d760bdc55c402b805601c44e9409388820de472c407180e204c41a2809306de00ac05389c9083e2732053c02b00e20af40538bcd139610644e64345812615ec015807107ea10246878e1f068a38ac5ca89be88130fd4049857b0056) (ReplayFast.packedGroup 6 0xb062db869b095e11545bb42b794b6107c53841d790c2107c42e417394ba107c53940cf8be62962062c1d705860d5c1c582c1061e01b40a78253082e087466980cf018a05545f480b502e615dc15b41738af60e4a067c57b02e6033c56f848482e7094c0a78cd300da105c2bb817302aa2fa405a82b7856e0c0c2288b7a82e715ec4df8ea105de05ca1c5c2c307160d5a1c9c0cf15be122a1c5c2c1061e15ec0ac837b95be2182062c57b01890bbe1bc80b705dd0c3e187814f14dd0c3e20f830e86af297c20f8a748693098403f433f896e0012187c14f14b1075e0eb85e11491075e20f81d6860b2fa46ab873c858714f420b85af05860c1469985771b5d0c161118c5e8587094c160c8e1083e239212fc4170af6103420741f584be11620a7c4bd0899050e71c8d20824b16dc6978261029e281c61c81e503ea08e40928143141635d2113c09d0aa62f9a066ce650c8a033411383b6819b19142a783af076e0df406642bf897a00ea15dc1730ffe0d743c64299904e0a644dc8ee5118d0a6645489b912710a1e128853f0aea16b466342698b620fb2105c20104ae3d1a0d8c17d1dfa07cc2ff4185883e02741e0866b0c2619440c241a5847a13220c3c4dd099e10fa0c2c20f0a1e0e4a0bdc4bd052505d62b28d3d0a8a2ba209fc04300ae0cdc6a940ed8586100c4b9815b11f5025e48f8c9d133900d610e855d1a1e007600e848902f600d40f7803d027e12ec164403581da025c01a82530a8219242c48527030a1d3c0254035812e03b40ba817b05361e2c00e81870aee03b410e8561049a094c21a8541091216441b88d6704d213cc01a82871a5e14b472b41878ad21a8433a883d0d52188c160818109aa300c5858f67163505ee04b8dd882eb10d47b040ed8912007448a809701da05ec24481750ae2061c210841d0a66118c2008443175d061e0c0838b1dc505ee0bd8ea7117505ee1ae8adf103105d64b18adf057503b600e8489122a025c25d80ed0536125c2fb86a702ea26fc19f856882eb025c37340ed874a0eec062c9bf0dc9025e25d81b0803b150400e857706e62adc63182bf0056025c57683050531025e00e8c63156e00ac1b982bf090635940768096803b0074295847502f603145498d650776372c14d817501f60554592856882eb0eec0ba84d71b6505d61dd8dc9107a124c7808962818b10d437d8349034a0a6c1298b7f04160d5c439401d86e200741b183fc803b0dc415f843509120dec10e801d018a12ec6944153891e205a00ec541003a359c0c38153061e138c258415380462aa40ba816d02a50dee02c805f06550d5e1ab835d15be1b6a160c2c1169a1c7a19dc267004504662f48d3b06762e646ed41158232046c7324109822a0422183c37b060d09260c781eb1a0507a60f48248822b045409a42078a7a15d42d38ccc812f081c04b44c984a21eaa24ccc19065d125629b8c06891f057c0ae88b889171214445841b112d121620c8f628903094c3c8447f82be3cf2229c24f0f55091e2448533083e091c0ae8452848f1e640af824688c72b94751815d117d0dbe29b836e88a7058441a436f85460dba15dc96302c22092119c3d5046602a415d8de8888315c43e843db854626221e3c3c51b450e8629b84230e410dfe2b78a6086ef282c0e242ab8556123a1b7c5db0a0a141c67084948557141c155867a86af1c4420c870e867f18141e68f14861b02dc12d830d1f510bbe2b08d8918963542172c9b5083e268a161c48910290ade27b832a856718bc6fd42ab8c3e362a0c2c06903090a1e68e8d2f046109fe15182a1153109ae005801705960d22124c26b0619017602e852084670aac1bb421d805200aa108c5610912130a07fc033059501ae21b806b056d033e7578f4f133503161198f94817b0dcc2298480805302f4014843704a2033c09785b7156e05e466582bf018a0acc02340c5886e372c07f80c5065e335457940cf817a15040148251086e1e1a05ec0cf0b5a00a421b82510ac204ac0978013049205e462d85010179033e014843704a2033c036821105060a046a0873d17d23334540814318ce1af2108c12f019e15841248be082f716dc66440cf826604bc06980cf005210dc12885610b6e05ec220827f05022f1427c8363042105ee2db8029025e04cc21b82510ac2092414381f902f612ec108c3ef1836159a0bdc12b005204cc0678211099e13ec21b856109123c642b186a10cea20f414d84c302f636bc7d1421192c60d74475417b80fe0d5c74941798a3a38d20b9c3db078e0f344cd413f803a38da069c7810ec2295a01fc67702e6034a014c561091216dc01481ef06c21c5c0fd813e805316dc2b08489005210d40f783610e2e07ec58e82870a4e04cc2208bc51be20da417282ef074100a62db856108c607ec0f7828702aa0954099837f0912150c69e86350d7e1a8434f833f0cea184c30d8dbd0586258c391836f04023c7c1088ea11982125c01f821d02f605e4014808708f6137c34785ed0b4604443b189b30ead0dfe1bf842688c712241b043a986ba23821b0c16d03dd0ca626b8752852b0d841598c7f18de0ea414a80ff065110fe5fc8c250ce50ec617b83b0885f135415281818a6a060427f84fd186910b62b98cec884f26d44d189eb132d0eb63f583ac8643370427e85091a35079e2448320829f))) (q (ReplayFast.packedGroup 6 0x2c652b8097082629ca057c86112ba02bc4e68a3914de031452440af819602c453a8a3914de2924150895d10c2057c0578d15047a30bc1dd87cb044e348c52b40af949213541508a7702be125c2d785f70ade14dc51385bf09e215dc05740cb816229d451c8a6f14920a8426a895d0e7215d42d380cb034a289c43080af82be125c33e86010c32084c0578cb30f9502be04e819714ae07cc21a80ae819728e45378a4912ba273443080c5854213540af8dc507a502c6524895d14de13541bd408d811a00ac53a408d94ea00a4537873915ce12fc04640af9a662392051c15f10c1028630983d2811b29d4014800514dd022672a8cea8107020c25f80b2810f1e4c5434083897a12fc041863f0009020e14984e709ca020c05286fb0259020e14984e509ce1d24096408189b216f2033c55f193d0196459882b102205844274063975e22ac49d815b1375016e60e896280870d94180403f82fa000201bc36d056900b6052815503c500860fd824f04b6281c61c855904c2046c0928376803714ec0a3400789720922000cc8f0002001c00d82f30221006e06582f0800f001c62683390003000431c8c7118e6021c00d8c91191e0a3419b804300ae00b42f586410ba20bf417f8037192e0fe463a80f3189a0084031808100ce168464481a9026e066c0d08c86806f323c00d8c9118e6000401685eb0c820bf41f885d11a7e00dc31c8c71010e016c63a80e7007e322c0998df880b718e4638805b01e607846268c8900420204031403f823618e4638808701ce322c0f68668806f323c00d8c91051a0cdc6398001006e0b5c01685eb0c820bfc23e82fd12ee0b6431c8c71010e010c02b8bd317ae326425184c5016631dc01385a1027a00fc0ce8c74807f010c00d8c9100ae18e46388087051a009c2d0863918e2009c13e85d1019e03cc0508c4d02ae019a016c01b1922323c6398001006e25dc16c828d066e18e463880870086015c0678bd517b202c46ed808d021e085464b8c75191602cc63b8027005a0bfc32185a3026e04ec6438bfd033e0a0413d828302060722016c05b0d0a006c5ea802c806f18e46388087003632441468337019e2f5431b863b0c8217bc17f80b11bb602340878215192e31d4645805b0d0a00b6263809517fa2a04141859d0ec90006639801b1922323c0008c93006e323418b8c4d0c7231c4043801b19220cdc067802d01e633a463a8c9502160b7433880af0bbd00de639800119260c441fd82e7076e00962388fa080030c4431c8c71010e006c6488c8f051a010c02b80cf062a0c4c6268c8d185a03cc63a810b004a021464483fb037a06fc64a8c8718ee000409d8678804b042c31c8c71010e323c00d8c91004a17ac2f68d3f027e03a40e583f9192e046c505834b193207440e98c89037a321a012c10b0c7231c40678ddc8037006c06f81590036001c06f82f08037006c64b8c95191e18e4638803f18ea02240128c4d019e076401b8c8c803718e40128c4d00360c946468c71007e31d40448311019e325433885e70bba250c647401b8106323420283470c7231c401f8c75011200946268c95019e2f545ec86710bbe0194082830b00360a5c1f880e9021604346398c8b04560892041c025006e313201fc2bb004b18e40128c8d0566001a012cc8f192a028c0888c730c7231c40678bd317ae0e3c14482dd007e009404180071b060cf40624111992a18e463880cf0196011c0198c8d074a2a12051c2f3000d020e1c780210c6e18ec2e285d905520f44210831d08cd00fe0888cf51355001e64980830c7231c401080cf007e325408c8c8d05c20e3c34081730ba6001c0514119807e325464980830c7231c40108c8f05be0ccc0eb8311062a324408c8323080a0e8c1478033058e378208ccc93191e0ccc64a82df019e325c23083550c8e046415b8c72807f324c31c8c710042323c01f83fb191900fe199831b05b6075a01bc03f0c72375431c82c1006e0c9414784bf059900fe1928c2d04a60ba45f1803f07ae0e7442d42c19baa2f8a15dc0f318990ade06582ec85670a3c01982e719a107664d58f310ce102be69d85e905a6001c057417986e20fa41768d54804b1a2c012831b0565033e0678c9305e605e2067c1d9019e323405f82ec83af020c1a98062819f033c6264179817e0132067c0bf009a0bd40678c9482e70c6c2ea41599b4a3132067c351191d03162768c98812f025c0ac829303ae05cc06280cf083e2982067ca77018b03141ab85431d6a033a0acc4b9097a075c06281790bca0adc69380ce812f0aec04b84bd06ad025e0ac8179018a15ec04b80cf17f219f42f28e9903ad05660ac80cf056e0314661862702f203142f281d71a6e3c7215dc1d702b205e406285e502b607cc32585650a063c14123c6170a2a065a0bcc179058636bc2bb80c5082e33c4578835d17e105e616185611b5e094406281a902f20b0417785b7044605b404b8bbb097608ec15d83ef1795025e06281a9048e14cc20f8096858316dc16180291b5e15dc12880cf0a7e331a0bcc1d705de36bc1618251082e16dc0bc8ccb06820c3c1c582c11c462d3417242c184b60b021c5c2c30052033a187c5b7199636bc17782c31a7a1a8434f868719760c3c4b1825f1c350c3e2bd8adf019d0bbe6d78577082e33c2161c41704a236bc2bb8bf706ad) (q (ReplayFast.packedGroup 6 0x371c1dc830700f6102a058c0fd016102e621880b9016302c469940bb9c72394468f40b180ae014402a8577174602ec5b580b116e902ee5d18cb10aee01b405d8d1d034e008c03e830a81772e8c307805700aa2e445f78d8d02422fd205cc05100aa02e45d18d0d1b4102e605480b90e0e1bbc02880830e2612e439f847703721b7205ccb2302621b3405d86f5010602e205dc7310862040205cc05100aa0274305873a8163394408840a9826602a40518747185e1cd405881bf07ae1cc2058c05300ae01545b186630c0e02c412880b90e1610dc5fb89630aea2db438d8713099a12d439f40b9837e0eec02b80531a020a7c1f087088163015c0298b630cc2194c5cb86cc81531d1c12885b30a7a088a053c069012d01c6053835d12ce150c2b2869f19761a8434384d70ade2e0477b80a90146106401a895b12c20dcc03889628153025c05384d706ba34444b340a786ba028c05485690d421aac33a86870c5602c420b80970832029c10e8963027a20f414d80b905ee2d9c44e81ab09b61e5413940b98a821e1c0d9895a814f029c4a940b189ae02a4771857112c502a605183cd0f3a0efc6878958814f00a4051835d12c615c405385690d421a741ba8096814f0eec1e6879d04760c32048c12b00fd021e2a083ef0fce305a034c06906e23da41fd8de880d3343c0188d58808f0f64048838c8063011c018866c808f35542608d0f002a092c2e6804700d21e2c77c82670f2e021c652406987aa2f6c6aa85cd01e2029a023c015005500f61228a831062221401f89f88063343c1ea80150a3a0dc42948525033a2b8a00ac0151a1e00c46aa803d008900c600a8d0f006100566878069002a05245644015802a04d4086855f046a011c06383d51ba900562a080a90abe011c086837100d205346af80150162054419840a9808e0f54086855f06e2149457180c7076901a602383d5021a157c1b8871500d214940638ae280d3011c1b885411ace02c40a68772808f011c1b880690b021adc1d34069815204341b8854117fe094c023814d00d208b40e080b911e237a205cc25309e61a42034c253187a02a40868d5f095a0dc42a08d670172127403481db1a3a157c11c823101761ad2034c25300d2072205cc55f0172347411c40a9829a04d426140478152011a0a6cc5d086a094c42d813587ae0dc4781810d0abe04d42bf85250aee053411282ad00da26c40d1422586e2150477c87a2826b094c21a8be4821b04342948b1c821b14a41298bf30b6e2aec1b88b2b1f1a04d201bc0c50e8a105439b810d044a12cc25e8b7d012e062425f8227178e1d043998ebd0ad2134c35080370ded089e5be8097031215d46c48ee31c420c62112c4bd0e9104360c484bd096604343a087490e8a1cbc2a28d0683db15f430c821310d2056c47641e388ee0ca20f0c0290ffd07661b38e8683af31ac6dc41d38402153430d88ad043e0dac0e8c0ad0769072e6d2866f039106fe2608d9b048201320dec02f009106966b48d98834316ac22586c8833f126c03f84af03be13e20cec371045d066e2b584470c7e13b467341738b4e173c0fb84e709f211b42608fa082e30bb46ac83a482b30a8c11341438afa196c30c82d4827b36f44b14125810213040264081824a02043e6802d0009049604084bf0f9903e670b809901f6055422240818102133c3e840818fa6050c3ce402d8fa61e7401687cd027a0202069c43102e102061ae86d30f121ab43e2402d8fa61e740168081014a05543518cff1a89020635185650ad215141dd87cf158612dc3e383c30f8500b63e98081005a0a1c015402d81021ebc3ce802d0fa502063e9879d01021f2456980a301f21f14052842102aa04943c484d906422dc404c83bb17b6034a092c53f04a616a411140f981f205643c440f981021f243e88441089e309c2148ad30fa614d436784d30b7a025c15e812508a203e4130849881031f4c29a85730106028c20c808102b21e242de84d30fa105662ba8e2081031f4c25987cf0a8a159435086510106028c20c85a90ae615d429a87c501021e240418b1d0f8e034c25f8de7053e1f0a0abc47707a6057c636414784a22f920a1cadf0efd04fe25e8a3a827b057c3bf413b89aa108424841378cea057c3c24125857a2a5c1ea8dd0823331945e740f58a6e03d2088c5770285040e03d8102821f106c34c40bd885202f2086c2b9012d042e2b885ba820b14dc31e40f5899e03d2081c07d04c903ce22c849a81d3020c51d40e7899e13a2067c23d08a500de328865f006d02c61b882328147023405184c114e9028e05184bb0119028e4ae808d014623941ae80ce814729c42a2895d011a02c425f80a314dd02c62b286a10c2619d44ae808d041a143405880cf897e29ba058c08d092637b414d8eb114910236058808d016202bc39c8005018b098c22b8348816312f4057ca6f016229d410e80c50f9602bc55d8bc6815f29bc4ae80af016229d406287cb025e289c1ae856911ca1a8435586750c5632840aa8dbd14e503160578a6f12ba02c453a835d11ca03143568a76818b21840578a3914de25740588a75079e15a43508651018a10cc33a815f16d2392404c850d09260a6c6e640c594ae025c15183c6816312e451c8a6f12ba02bc4308a71016210cc7a080c48197057c0f98cc30821031623b8b411851) (ReplayFast.packedGroup 6 0xdc42ab85750a7e05144fa8039003e37a2023c5750b521a4415e8083006e115c6e78ac3008e3e0c083832c807300e42ba816a812700b435085350b82344427a40618b9a0d8202ac25901de010a016c02d0ad20eec03080551b3a352406040558152033402a8d3d00c200b404185690776024c01a8b0701a62b3457581051c31034e1e18afb1676079c6df40cd80aa00b404185691a7a28ec1e78131101102a625d806180aa00b404185b50aca151427e84ff0ad234f45ac8b5f099e018416c80a901d6015c405882f052a0a6c58b841d10e502a6098802c80c315942a285691a7a2ba44de83c306ba2ce400a893e80ab00b40418569077615942a284fd09fe2b4c6348b6f088e2eb41ef803b1ac6328c1e78697075a2c54439402d8ac200b40308055005a01842b285451a7a033401680a900c1033625f8ae880c3018400a85690aca151469e80cd0792034c25d893f00e22d62069ca3b00e2242a066cb5100e224d2030c5690aca151469e8561155612ec5a9402d805a028c04b80370ad215942a28d3d0ac20efc1e48e19097628c46a8888f08fe2cda016c5690ac2028c1e68d0f0059016e1de8061081101061d48958803300640204053803215b2021c0191ae1002600c8008803b007406984890076010c07b898712c634f42a186a100b60a6c0a980cd006a014a066c68708f2133c0cc4043803a10c407e80cd091200ec0ba86a1130e25ec4b18983120e1374021897881fb122401d81750d4219d415880f7803a03360af8858803b122401d80cd003a1a840ba40d38422055400ec55d017e122401d80cd0d4234f42b4801d0f41033633a8dbd147d032e04184c280a731ec15083da800f014c05880070b4e153c6bb8c810349014e0588007091212e4029896f117e118c5fd88370cfa07cc300819680a7033423b80b1000e118c02984d701963d0c10089dd1a4e212a065c0d30776191411f859300ae014c058819b144a032c3c183cb112d034e003846300a612240b680b1173a28940f9885e80a7014c60a8593000e034c231805705b2191411f878f02b205c448d40d38b26015c1dd8645047e1e3c1e5819b124d014e003881d019a014c46840cd897226a40588007156224a4065889a8173049c6b040b1982a06fa003c207000e066c0584007817215d4244845704a6334c5f281731cba164c244825319a61e2c22b80cd04c62b9c00340cd8912334c2d3854f033d02e62c980b900ad02ee16c80bb0a9e066c13440b985b202e205dc3691f4238f205cc45700fa0da2058c59300ae191416c83e50099001e536854f012a025c1dd85a7000e266452b89fd154219ac30983d31111001e02b82a3012e001c050cdd312c5001e02b80070546025c536854f012a0eec6d181590cb2057c30c8e611095001e536854f012a1edc25c856b000e1ff401f877e812b06fc110407d87ba111c0664061854614142bc82aa80af29b402b8061007613045354061897e0afc56c405780ae28dc03084bf14c901864ad8a4706ba238c25d8a670f1639d41528a5480af015c4ad8a6506ba1ab44714057897e28da02ac2d90009014e0be80a102be0652028c14100c206bc63e404f83f60c146f840198e8601f400c8b6d0d121a8c3168569107a0eec14d804f17360152027c01900fa2db4344862d107a0a6c028827100561a8c2b483bb1a7a1a34310805300ae013c41789e70171015602b8055012e2ea203ec09500fa05ec3bb409580fa006404a86890d4634f42b2877b0a8a02ea04ac07d012a1cfc39d80190153158419f409580ae015423e84cd09961dec26984d10e02053c3ae407d8e7600640288271005601ee0418036809f00642b483bb009e034a028c01900a2025403d80fd015101ee00c80b100a21ca4014807b1a7a01f43be40b1812a006439480b100a21ca400c8d3d01fa03dc03e871a81fb00640288d3d012a1ca43bd807d9aba01f207bc15f02c200640288d3d0e521bb401086d8812b014404a8018817712cc39f40b98ee22d8c3b440b180520144054c7250a8e159400c4095896601f6747873e80a31ca402886a10d0e1cec5b6874280a314fc350865f00a6015c03e85b70106028c0288021012a1d2a028c7030c12014402a86f50dc2056c0db84d30e8501f603e853f0cbe014c02b874b0b6e020c051809587fe05a439a407d8c2601f437a87030e3a3bf4370407d8b5a197c029805706ea03643988b630e6901ee6de8beb16d900663a380a901721ca400c86f500a2015438186e103e6056c0da8d6c803302c400c805700a2160c5ba825301ee2f9200cc07d00a202c402a8019151e2dac24082531e5601ea03ec0190902394c748807d171e02ec00c8e910162014c0288c45188e31042ca874a80fb120471c40198236120405881011e66154429e805700a201545ba8c530b06347c6008095003214c403e845b0b4e079203ec05100ae0154629807d069610f407e873e8203081c22d83470686336a07ec6bb0316313a078c253038e301408440b181622e8c078842b1a6503c607885a701622e8c03680fd163a025c398873500a6015c2b98b630c4214dc2e1872c81fb12f439d40f18e96094c3c88e0f01622e8c2d78b1d012e01b405180f101fa1d443af85390d62135425e876c81fb1cb43988d1309821caa078c7350cba014c02b83ff0e9501ee08e853d0aa2)))) (q (q (ReplayFast.packedGroup 6 0x2fe0018786816b000c11140ab800616e2043c0030c9101e60018ccc80af000c2c8403b800614c2014c03d014500460078011090d00260c18008802b34c40154007802a001c5124015802a30bc02b401d8146025c1de8390800f256c00e8079002a00a40038a6d08c6019200ec01d082e02aa00ec029002a001c5368079003a021c26a80ab086e00ec43e40878052135400a8087086e12e4580401d8ade14ec00e40ab802a021e69984c1037901e600a8057035a272a032c20104ae329a02bc04d09820052014c057002b29ac00a8a6d006e010c532801514d629b401b878b008600a45d68064805300545358a6d006e1e2c1ae88e2802b29ac01480150055013e0558e86802b29ac05a807914d6238c027808714ca028c0a784690029013e03c8a6b0a8600b435086870cea238c073856f00d2013a03cc07911c629ac05ac0b51dee256a05ac593016901e6034800316961924054807914ca025c535802d0d42194430986750a8615bc4ad80a314aa03e465f83bf0186143c2464079815229ac01686a10ade2994027c95b148e0d1452a402994d602fc014849f00f21224063876b009d031e05f802908ee29ac0098a6d0a8607bc6018eb28053034453580bf005200b43508675002629b42b780c703de05546de8b45160600d41a28b20818f031c53580bf005200b435086870cea004c536854301ce29a2068c0c714d602fc014802d0d421a1c33a801314da150c4d48035133204bc3ce89071316039c4b140c794d602fc03cc029002629b401686a10cea12242318dbd00f204f205fca6b002602d61498a648157095c30a40a786de0012047c2a30009021e0418a6480f324ac77b8b4280cb22fc03889a680af12f4532403382ba3e2a00acd1109a2243c0548afe800700cc00a8cdf00ae0eec0018b88802b00542c28d9280af015c179804d01ba01e202bc033002a161427c4033806627ec04382f500ae045c0478033002a14fc2c6853d17960a642eb81c880af023c01980a700ae038c03240a7811e00cc2898519077634d402bc0150a7e163429e8da50c72072402b408f8066037400a858b0a7e163429e808703963694176824d06c20bcc197408799be00ca032c0db171500ce01985130a82146417a8065076a2e2404780aa806713b40198c0e80f3037c60b40339826001401982db181900ce2c5853f0a8200cc16282cb051e3854195406585ea03545c4401580ca01e428d80870a260052043c07900ca146c05a80790452031c05f80650a7a029c0998086814f12ec05340c780f214f406380b70101031e28d806500f202d61428281177101e605384bb09de145c2898bb10961019606380b500f214f4122853f0a8205b45dd829901da019401b826d00c6095c60440c78a26146c29e80c703be077464f40c7816a07f2053c53f0a2614f428c84c305ea0ed40638b8901a235e202bc2991705005600a82810461005605a81f91855001600280151479001625c8004802b001425e8a3b10b200544aa847f147d00ee2a4817d0402095c312401d84ae193200ac0e9002a007401d8057083601a456a403b882e00142bb80a704a61aba00ec2bf0009005600e803b00f6005200ec01501d2242c10a801c802b03a40028015057e27b2074c95501d215ec00284bd1476237442c8e770ce632ec2fa8005082e15ec6998577147e28dc7218e8281d3005400ec005097a28ec42c815d0352105c0b689c51a4e287c11e8bbf028d005642c8005027e15ec0ab8954800b290400280e90912007410e4005802a28ec0798a41147601440024015948214d4621821d005a1a8c08081030b7a195c2678add043a258c01686a10ca2184c33a806d002a2b4448680fd1709040e2448903012e290400ac01504390406520821d005a1a8424485351886290c34a85c081fb0e2407c401d9476007470440f7975a00da079c07b0009034e0af8f250921030610e809707cd00de02880d3018200da075c9090b81034e069825319a60312069c5350182025c01686a100f603342e080d311ce036626788ea81a7030403884d314f50336641807112110306028802d0d42030413085570892020c1298cd302590306569853507ea1bec1578755042e1702052c6fb15a6282c17d835880a3004c015404786be15e40ab4021828201441378c568027008402380128043004c1438013014a30ec57340138b5a07d4009802107ed004e0098133004216b409780d30aae0334081825d018201fa066c34d08de10e40348097014633e42b44013826600842d68013025e034c2ab846f087201a404b84650145004e0108c1f025e097412880cd1a8611cc5058aad00d2004a066c0770199034e03481e0819b126c6f840c184a2334a010c02106ea04bc702825b04a216b41b08437002603ca054c17b008e020c0548037005502a60bd85a9029e12f425f804301b22a1c04180a30d9629445208a5f14d613441b683bd1a3101be4a7817d107d011e0bd858715cd010e3c5801a807b15cc3494039810a0cd4021401f810616a401b85228037011c22b8309031a2d9404180370056011c25e8b19161a2d1c00f87270dfe1c6400d86ea803f155c1b88083006e007c25e8039007a343c117403d873e1b0201cc3711ed2020c01b8b650056011c2ab857506e214fc259814b097e115c18483d900de0bc41cd803c803f) (q (ReplayFast.packedGroup 6 0x1c0338419065100862d484e1097202e427c835b09d6178c6a484bb04ba098412280b30042070c02a402b814a01f402c807d15a6001c01a82f900fa00d4041800316de18fc01584db08bd00ae01a800509122b4c31f8bad000e136c01580a501862dcc03a816100fd029631f84e70aae115c0d080a481c3333c03940d989760332001c00314f901be001806e81af000c6f140d1800607b2066c0031505032e0018298818f000c5a340c380061722060c0031e0d02fe0018b5a817b000c58640b780061d6a057c0030ee9024e0018a2e810b000c57c407f8006245a03ac003132901ce0018a9e80e3000c4b2406d80062682035c0030dd501a6001892280cf000c37f406180062a2a02cc00314a1015600188ec80a3000c4ea40458006297a021c0030e91010600189c0807b000c46c403b800621a201cc003118d00de0018892806b000c543403184a200b621b80be805715d40434029800601ec4a040158b9a130a009c2090075000e009817b005214d400a802d0d4600ac0038003008a18345254003800600d400a8031006e0d9435b8bb4806f00dc01640318266000a015c015005a000c01a8577010e00ac12880368057031c0014015800604cc01540038146000c00a802d0d4200e401e8155006200a400a802d0d42184c4af820d0a1e030c0214031805214d4018403d8006005401686a1005214d40188003002a00e412980130ac201b461f8d7500ea34bc0b3820500cd000e01c80290006028c01e85cd00da03ec21b83631aea0cbc04c802b053600b435086511c66296201ec003005214d40f7802b005a1a84018c03114f6292c26880ea806300a465440038146004c01c803d000600b43508253005214d40208007085601cc6fe8031012e03ac028806d06c601ac6be8cdb03ee06ec1818e5d01e10146014804587e629ea020c02d0d52188c0148041077e010e0348a5880832f740148a7e800700b434f8cbb005216dc03481fb000604bc05180070ffe0a4453f403d81b600aa01cc0290a6a00e404b803d005600b4350804101d500f601c80970052004c2db8003007a0104049403d8052004c4b48041018100e601c801500c200aa01cc0290a6a00b435180a300722adc0038041007900e601c802c8083075453d4039806a00de014804311cd004e00980f70145004e01b878b002600e4022859b0082014401b85cd005a1aac315856104ea09543f04045806e01040288261005a1a8435180290a6a00f407580070ede0dcc22a80bd00fd010e014864b1451010622e8051005a1a840148535122a32a40754039803600da01ac02910c600d42b08043052500d601b87a8805300d40348028806b00a401a8087026200bc0224035806e025c01a80391a22010456f8895085e221a020c037084d00e626784d5149e00d6020821d005a1a8434380390af611e40148035137e055433a8c591079010601a80390af601044df40398072001401a821d005a1a84014805500d2010452e82a31001015610e802d01c21a8201cc055091200e202ac0290b9a00d410e802d0d421a1c33a8561010201542a180e700b236dc04e8a5c80b3087401686a10d0e00a401a867500aa150c073804080ab00d410e802d0d4200a42b080810b9a00dc343867514c202746c780e7151101060af8866806b087401686a10d0e19d40148963027a133c23c811e805300d406c8059006a00a427d821d005a1a7c04286870cea14d42e0809711de23ac37988b511c2150c41e8dbd068a042c14d829d054e237c10183b10d4900d60428cc30cea258c582882c8053158401a80410b9a00a40658070805300d404286750052036446d80d08053016401a821d005a1a7c65d86a3010a14d406c80550052001a02ac37309f61a1c29a85c111de23ac12f88e88083021405b80850cea087401a8489122a01040688535005a1a8c02a88de8083016404280711986010202cc21d005a1a8c0428675091214d401b8435015e0624631800700b224542e08deb0e1a330c37c405980b2005c37d8b8700e20a6c41e86fc815f08741308037005a1a8c0428675091214d406685cd07ea01c405788eb099e20f401e829b000e10d405f8373179a1154083849881a320f449e40cd843a00b43518085019a122448a8535016e183406840cd91be330c4ab40b7891201c406680a3092a237a042c6a1005a0872020c041006a255c05b89ff0536021205bc0050542021673a8960808302144ab804113460a942118180808334442118040810b135c45a405585360a8430680051c0e001a01cc12f005604bc0988d0f006e025c0948535005a02dc35086a300aa00e41dd83bf06fe16f452c8495099e01047d4837d06f207a406b842515ed015609880a2807304c4687812f007200b4355862b0d52188c10a8037012e11ac232833501c603a43bc8abf04ee09d4042805481d304c4687802d0d52188c04b846508722f746a6800680ab073c089805481c7343c098809708ca10e405b855f0ac2038c6eb837907c6284a071cd0f0262025c01686a108ca10e432880b7000e3d3470180048073025c5118a5714b2119401686a90c4611ac355862b042a00dc13a8277039e044c0718767007203bc12c40e39e6e133c52e40df853e001206dc12f1efa0c9a02bc5b700ad035612980b481a32b4c0034003800605a2063c0030b11) (ReplayFast.packedGroup 6 0xdc013c00b00690016002800b00b100160308257040214ec2a4856f00d233dc56284a102fe129405686c7087209d431386290c2617c4318820f1d0a0dac045802702ca0ecc2fc83bb00ce014c145800480d318743148274806f095c01b402980d200a2022c045005101c604e8124800f001c001406f8062015a010c00110d50036010800c800734cc001406d80422e7a035c02101d901a611f800280cf0f8400140618aa2000a02fc5af000501760108ac080b3008443b40578042288a02ac02110dd014601089748097008443d40458042090a021c02110f101060108abe8077008442b40398042254a01ac021145100b60108a2a802f003c00b402b870204c404b4029800613040018c370099009625c8002804302c4001401b809a003e260800380620114038800f013a0204038802d0006009411d801b0002030404b8bab01b6010c2de8cff00be0832007c0710002009406d80c1005a025c5d5804301a1000e000802501b6000c149816c8007009406d80010076008404b802b008200e42b78035001e000c0f180d9005100ae0158035804a036c02f402b804a2efc0158251086e015a015cbbd0042025c007802501b6010c02c804500560152010c03b004a020c0108bbf015500b609980248057000c06b802a8033080c00c402980da010c6c480a6804b01c401a802d012e00a45d580010086030402280a300aa15f430c804b002e00ec0ad8025097e000a025c001018230c42878f05007500d601680970052010c00080c1007602a40018021004900b602280710106000c0148001008600b430b85f700c200d46d48054805b024c0418003005200040218061006a01540b0802d041a19f41674035810615bc0018087006a004c23c841b00ba196a016c62b005900a6049804500e201440148059054a012a014c29b029e3ac401440519756010c028805f0016000c0518131010202741098f4b0069014602a8001018232dc040841f0b8217f402f893702de01440ff803b03e63b6412a823702ee064a02fc00b019501760af803a80b705f410d404b8152000a021c00f0006133c01a403f8062025a01ec0df002e379a01bc2010a961892018cd0f02f20132016cd6d007500ae15280248053023c00140258a6e050a010c025000500161718004803f0b44002401d878a001200bc3bd0009001e2158006802b0de400340138aee001a008c54d1a09003e0008292801b15d419d400b82f60006007800104c200342768cdd1a063a4400589a4801b003c00880010982385400684bd0b52245421b804d065e336c1f5828f01fd004600784bd04a6334c0628000801b0004006800f098212f400b802b0b52004c00883eb0099004604b895914b2296c470885d00223802009c00f0982001425e80170b5215d412980791a661e2c3c88417148a296452d842d000d003600784c1000a00ac00684bd0702025c051805b0b52257c2a7818519660492007c01700560334000800f00f6000c23b80130702025c00a801d00b90056000800f0051004e0098001001e01ec0018017003e135c00a8068803f003c000807b0196005c0668001001e01ec00e802b0006004c23b855b002a025a009c001001e01ec00b80cd017e0164009801d80061424038805501ae3a92009c001001e01ec00b80cd0056000c23b80cb0ab61084051400f805616a42ba80a900f21e2c06a8003018e004c52b806d001e0212009c5a901aa031c2ba80790152000c00b80cd07420162006c00d012600041308a0700860242006c4bd003e094c669800d019e0002006c01f0f1615d42d4807909820014006827f04a602d40038a2306da34cc20b801700560004009897512d6022400e40138026362c1e38cb30fb5004e32a85f714560324510400d803e1e2c51185a9098212f42ba8d330a1601e4002854f005625cc55a8013077a0a7c1a78aef017600343ee401f805612f426080010246007c51480a312a603b42cd8bf90cfa186433d861f000a28b4106850f1b16288c21a8b3e803f005c515401380e612f454d40118cfa1864069400f827600da006c1851451000620380010a9e16a40098095001a0eac08a8666801b00042a78013002e130425e85750096003c0068010802700042d480dd186500460088012803708040284001802e16a400081eb031e1ae2000c0010d5a006a000c01b002e033400f806f0042000200fc0350076155c00d8017019a007c01e803f004300c4122401f802e033423e8051002e03342d4854d1dfa185c30886030c36341412a8cd7163d006e02c8021097e00ac04680210152006c25f8045000a00d418f800700422a7400f40218006008401d802582be01c2010c00309aa005c0668eed00e2000c01d83d300a1005e2d480170042138427c4021804212ec0128d60802f12ec27085a90cca115c00b84b309721d340018021005602f427580070ae600140f8825501722dec67e80bf019633bc15080e0802f0014010802b0016005c02f807706d2105400384b9096602bc01a80b700060b241a78c10804316a42ba807909d600840ef802d04f207f2010cd4909d602e4270802b0b5215d427c835b097212cc2f18003006a15c4267847900421a440e2809700bb032c2ad40218b52138425c84b3000602e427c803508f215c425d802b0b1e008460c80af04d61c5c0358c6300ba))) (q (ReplayFast.packedGroup 5 0x6c450c40158026005400ec00b10c50056005801d0026273c00880150076027400f80130046189c6b688e680470044309821302b6204a00fc00b002600d200ec00500260044100817d1162009a00cc20104ae016a00ac0130062002c52c40138026007c00c80310026007400a84d5148900560188013002a004400f801d0ade1244522841d000d007e0098046803b00c4009885d00be00c40098015000a00440af801d00f229740c3845f04aa0bdc011401d8026006601880571a4e238200ac013006200045304013802600a400880710031004e000803313ae00142a480450022004c60a8061001e023c09b86c30b2e10e41d78131002a10ec05140198022004c0078477011e30a2009c01100561dfc04e8013003215ec007808f1b7219ec30f802f0a1e0e5200cc01100561dfc000886b0066003c04e80050a9211dc047801d1b46195432785f70c0632ec24984a70952058c00f839900321662015c0330052003c047802b1ba6214a019c00f0022023c0198005006e15bc0ec854d040211dc29d80390cea17c441e836d000e209201cc005006e153410086c31cbe00e407a804a8073018460a836b17660eba01bc1370cfe3422019c08f08ee0004435815f006d00be047839500a60e62008c82d001600444af4013801e0072008c031004a00e40088013117a349c4cf40138022003c01c808f116a34ac6ff8032802300c4007801300222562009c03112b2106c0034011811e0282003c013000d002609c800880070094001800514f1000e002886500a200140088003099e017400880510006133c0278962800714dc2b7805904ae193420b8003005e003c0244059800a00b2028c0050022010c02c8051040200146c0805c80b3001402788c317a20bac313404f82be0192021c83b0086013c4114055804a2852008c005004a2742002c4dd000a00444e940478062217201dc0290249004626e88670062003c01481250016258c53d8a5d08ee023c04e8c28800b0044002803880230014416817d04ae004410c80ad182a36c41db401184ae01a2002c5490ade14ec100800508ee3054030801104ae01a456280ad0d8e09d421c86270be20dac1d94011800a0044023803a802301bc0308c15000a11dc2b78059094a074c339861100220324100805308ee12246f2849300aa0e0c5e7405986d6018460a84770402152402c84ab0d06172c0e8821e80b305f401d4055873202640aa806b01f60152029c57b070e0e140eb820e806f1fc474240118062003c0478056800b164c0028037001606a4100821500d6016410686110c3601b400840378016095c0028201174a218a002c00502fa) (q (ReplayFast.packedGroup 3 0x365c72f8d0b1162010c04f809b039a1b0c003800908360db423d8396802b00c452d4013800a0152006c025005a0016009802700160014098801a800b006c0148011003a005400980170a92001400c803100be001c5008a0d0876165c36186510cbe043c17b800d00f227cc007803c802f004c00b800116a1005e018801314b2005c018801314b2006c0148011002a14ec00080071432046410080990062153452c836d0ae6025c5ae847d0dae14446718acb0c42039200ec01300390056018801300220054010801f00520004005893b101229640208063013a07cc1238212803f005401080130022002c000893b0082) (ReplayFast.packedGroup 2 0x7800b004a00040028014800300040268011000a00a40018b59143a00841008d8116bd000e0148011001a00140018007114a004c1008d971a16064445840078052000c008800d011e001c0af804f001204c401f4009800a3cf450d40078ade00a4008800510a21ba4100820b0a96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21719 : (runProg 6 (evenMask 217) (s21719,get4 s21719 0) p21719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h68 h78 h80 h84 h90 h93 h99 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u80 (R u71 (R u68 Z365 68) 71) 80)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s21719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 Z1239 57),Z5467,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2320,Z6516,Z2320,Z2320⟩,Z3515⟩,⟨⟨(R u7 Z337 7),(R Z5142 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u80 Z1640 80),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2542 121),(R Z7522 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5245,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1898,Z5727,Z1898,Z1898⟩,(R u57 Z2940 57),Z4251⟩,⟨⟨Z938,(R Z5357 u90 90),Z938,Z938⟩,⟨Z2136,Z6108,Z2136,Z2136⟩,(R u126 Z3198 126),(R Z4756 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5067 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1366 u28 28),(R (R Z5510 u29 29) u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2362 62),(R Z6576 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3611⟩,⟨⟨(R Z461 u14 14),(R (R Z5174 u84 84) u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1724,Z5609,Z1724,Z1724⟩,⟨Z2626,Z7727,Z2626,Z2626⟩,Z3859⟩,⟨⟨(R u71 Z746 71),(R Z5273 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1951,(R Z5764 u117 117),Z1951,Z1951⟩,(R u121 Z2956 121),Z4320⟩,⟨⟨(R Z1072 u117 117),(R Z5380 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2183,Z6240,Z2183,Z2183⟩,Z3258,(R Z4788 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5087 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1439,(R (R Z5530 u29 29) u93 93),Z1439,Z1439⟩,⟨(R u107 Z2428 107),Z6923,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3663⟩,⟨⟨Z550,(R Z5201 u90 90),Z550,Z550⟩,⟨Z1757,(R Z5643 u117 117),Z1757,Z1757⟩,(R u120 (R u116 Z2709 116) 120),Z3881⟩,⟨⟨(R u65 Z840 65),(R Z5308 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z5822,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R Z1124 u118 118),(R Z5417 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2255,Z6368,Z2255,Z2255⟩,Z3322,(R (R Z4813 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5108 u29 29) u84 84) u93 93),Z247,Z247⟩,⟨Z1597,(R (R Z5550 u29 29) u93 93),Z1597,Z1597⟩,⟨Z2459,(R Z6997 u28 28),Z2459,Z2459⟩,Z3737⟩,⟨⟨(R u80 Z591 80),(R (R Z5225 u29 29) u93 93),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1829,Z5692,Z1829,Z1829⟩,(R u120 Z2856 120),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩,⟨⟨Z882,(R (R (R Z5335 u29 29) u90 90) u93 93),Z882,Z882⟩,⟨Z2067,(R Z5871 u117 117),Z2067,Z2067⟩,Z3071,Z4560⟩,⟨⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2276 107),Z6432,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3413,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4893,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5472,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2336,(R Z6534 u28 28),Z2336,Z2336⟩,Z3528⟩,⟨⟨(R u1 Z392 1),(R Z5149 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7578 u28 28),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u78 Z703 78),Z5256,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1920 u117 117),Z5732,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2944 57),(R Z4267 u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5363 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2145,(R Z6130 u28 28),Z2145,Z2145⟩,(R u126 Z3203 126),(R (R Z4770 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5072 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,(R (R Z5515 u29 29) u93 93),Z1375,Z1375⟩,⟨(R u126 Z2382 126),Z6592,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨(R u78 Z484 78),(R Z5181 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1734,Z5615,Z1734,Z1734⟩,⟨(R Z2635 u52 52),(R Z7742 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3863⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5287,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R Z1973 u118 118),(R Z5770 u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2960 121),(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z1076,(R Z5392 u90 90),Z1076,Z1076⟩,⟨Z2188,(R Z6256 u28 28),Z2188,Z2188⟩,(R u126 (R u120 Z3292 120) 126),(R Z4793 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84),(R Z5092 u84 84),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5535 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2435,(R Z6949 u28 28),Z2435,Z2435⟩,Z3691⟩,⟨⟨Z575,(R Z5207 u90 90),Z575,Z575⟩,⟨Z1761,Z5657,Z1761,Z1761⟩,Z2740,Z3984⟩,⟨⟨(R u65 Z849 65),(R Z5317 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R Z5834 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R Z1128 u118 118),(R (R Z5421 u29 29) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2259,Z6382,Z2259,Z2259⟩,Z3333,(R (R Z4818 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1602 u93 93),(R (R (R Z5562 u29 29) u93 93) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7033,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3756⟩,⟨⟨(R Z625 u29 29),(R (R Z5230 u29 29) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 Z1858 116),Z5701,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z2877 u117 117),(R Z4169 u84 84)⟩,⟨⟨Z909,(R Z5340 u90 90),Z909,Z909⟩,⟨(R Z2078 u72 72),Z6052,(R Z2078 u72 72),(R Z2078 u72 72)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4587⟩,⟨⟨(R u71 Z1172 71),(R Z5450 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2283,(R Z6456 u28 28),Z2283,Z2283⟩,Z3422,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5058 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1312 u28 28),(R Z5490 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2345,(R Z6548 u28 28),Z2345,Z2345⟩,Z3563⟩,⟨⟨(R u65 Z424 65),(R (R Z5153 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z5591,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u52 52),(R Z7591 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3823⟩,⟨⟨(R u7 Z723 7),Z5261,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,(R u57 Z2948 57),(R Z4288 u90 90)⟩,⟨⟨Z971,(R Z5368 u90 90),Z971,Z971⟩,⟨Z2157,Z6188,Z2157,Z2157⟩,(R u126 (R Z3210 u118 118) 126),Z4777⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5076 u84 84) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1389,(R (R Z5520 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6652 u99 99),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3633⟩,⟨⟨(R Z517 u43 43),(R Z5192 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1746,Z5627,Z1746,Z1746⟩,⟨(R Z2665 u99 99),(R Z7763 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3873⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5294 u117 117),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u7 Z1981 7),(R Z5775 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2964 121),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z1086,(R (R Z5399 u90 90) u117 117),Z1086,Z1086⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6280,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,(R u126 Z3302 126),Z4801⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5540 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2440 107),(R Z6972 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3708⟩,⟨⟨(R u68 Z580 68),Z5214,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1768,(R Z5668 u117 117),Z1768,Z1768⟩,(R u62 Z2780 62),Z4000⟩,⟨⟨(R u65 Z856 65),(R Z5326 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2052,Z5842,Z2052,Z2052⟩,(R u121 (R u107 Z3047 107) 121),Z4523⟩,⟨⟨(R u7 Z1139 7),(R (R Z5426 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2264 u43 43),Z6408,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3373,(R (R (R Z4822 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5117 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1606,(R (R Z5567 u29 29) u93 93),Z1606,Z1606⟩,⟨(R u80 Z2489 80),(R Z7097 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3763⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5235,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u68 Z1862 68),Z5710,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4192 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5345 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6068,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 (R u57 Z3129 57) 62),Z4647⟩,⟨⟨Z1182,Z5457,Z1182,Z1182⟩,⟨Z2295,Z6476,Z2295,Z2295⟩,Z3428,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5062 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1362 u28 28),Z5498,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2351 62),(R Z6555 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3570⟩,⟨⟨Z440,(R Z5166 u84 84),Z440,Z440⟩,⟨(R Z1706 u99 99),Z5598,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2589 116),(R Z7596 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3835⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5267,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1934,(R Z5748 u117 117),Z1934,Z1934⟩,(R u121 Z2952 121),(R Z4308 u90 90)⟩,⟨⟨Z1023,(R Z5374 u90 90),Z1023,Z1023⟩,⟨Z2162,(R Z6208 u99 99),Z2162,Z2162⟩,(R Z3233 u64 64),Z4783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5081 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1393,(R (R Z5525 u29 29) u93 93),Z1393,Z1393⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u107 Z535 107),(R Z5196 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1752,(R Z5634 u117 117),Z1752,Z1752⟩,(R u120 (R u116 Z2697 116) 120),Z3877⟩,⟨⟨(R u1 Z814 1),Z5301,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z5782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R Z1102 u30 30),(R Z5406 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6360,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,(R u126 Z3306 126),Z4806⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1579 u29 29),(R (R Z5545 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2446 107),(R Z6992 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3715⟩,⟨⟨(R u80 Z585 80),Z5220,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,(R u62 Z2792 62),(R Z4123 u84 84)⟩,⟨⟨Z873,(R (R (R Z5330 u29 29) u90 90) u93 93),Z873,Z873⟩,⟨Z2058,Z5856,Z2058,Z2058⟩,(R u121 Z3057 121),(R Z4540 u117 117)⟩,⟨⟨(R u7 Z1149 7),Z5431,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2272 107),(R Z6412 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3384,Z4828⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5122 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1634,(R (R Z5572 u29 29) u93 93),Z1634,Z1634⟩,⟨(R u57 Z2512 57),(R Z7502 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R u78 Z683 78),Z5240,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1879,Z5715,Z1879,Z1879⟩,(R u120 (R Z2928 u118 118) 120),Z4212⟩,⟨⟨Z919,(R Z5352 u90 90),Z919,Z919⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6088,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 Z3181 62),Z4689⟩,⟨⟨(R u120 Z1217 120),Z5462,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,(R Z6496 u28 28),Z2310,Z2310⟩,Z3488,Z4866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4885 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1245 57),Z5468,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2323,Z6520,Z2323,Z2323⟩,Z3519⟩,⟨⟨(R u7 Z338 7),(R (R Z5144 u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u80 Z1642 80),(R (R Z5579 u29 29) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u121 Z2547 121),Z7561,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3792⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z5248,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1899,(R Z5728 u117 117),Z1899,Z1899⟩,(R u57 Z2941 57),(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨Z940,(R Z5358 u90 90),Z940,Z940⟩,⟨Z2140,Z6114,Z2140,Z2140⟩,(R u126 Z3199 126),(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5068 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,(R (R Z5511 u29 29) u93 93),Z1370,Z1370⟩,⟨(R u62 Z2365 62),Z6580,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3613⟩,⟨⟨(R Z462 u14 14),(R Z5177 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1726,Z5610,Z1726,Z1726⟩,⟨Z2630,Z7729,Z2630,Z2630⟩,Z3860⟩,⟨⟨(R u71 Z748 71),Z5275,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1955,Z5766,Z1955,Z1955⟩,(R u121 Z2957 121),Z4332⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5381 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2185,Z6244,Z2185,Z2185⟩,Z3259,(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5531 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2430,Z6926,Z2430,Z2430⟩,Z3665⟩,⟨⟨(R (R (R Z572 u4 4) u16 16) u28 28),(R Z5203 u90 90),(R (R (R Z572 u4 4) u16 16) u28 28),(R (R (R Z572 u4 4) u16 16) u28 28)⟩,⟨Z1758,Z5645,Z1758,Z1758⟩,(R u116 (R Z2716 u84 84) 116),Z3882⟩,⟨⟨(R u65 Z843 65),(R Z5309 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2012 71),(R Z5824 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3019 57),(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5418 u29 29) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2256,Z6370,Z2256,Z2256⟩,Z3323,(R (R Z4814 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1598,(R (R Z5559 u29 29) u93 93),Z1598,Z1598⟩,⟨(R Z2475 u64 64),(R Z7016 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3738⟩,⟨⟨(R u68 Z592 68),(R (R Z5227 u29 29) u93 93),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5694 u117 117),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R u120 Z2857 120),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩,⟨⟨Z884,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z884,Z884⟩,⟨(R u120 Z2068 120),Z6036,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3092 u52 52) u64 64),(R Z4575 u117 117)⟩,⟨⟨(R u71 Z1167 71),Z5444,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2277 107),Z6440,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3415,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4897,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1296,Z5483,Z1296,Z1296⟩,⟨Z2339,(R Z6536 u28 28),Z2339,Z2339⟩,Z3530⟩,⟨⟨(R u1 Z396 1),(R Z5150 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1668 1),(R (R Z5586 u29 29) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,(R Z7588 u28 28),Z2570,Z2570⟩,Z3806⟩,⟨⟨(R u7 Z716 7),Z5257,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1921 u117 117),(R Z5734 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z2945 57),(R Z4271 u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5365 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2147,Z6154,Z2147,Z2147⟩,(R u126 Z3205 126),Z4772⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5073 u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1379,(R (R Z5516 u29 29) u93 93),Z1379,Z1379⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6600,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3619⟩,⟨⟨(R Z490 u90 90),(R Z5182 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1740,Z5616,Z1740,Z1740⟩,⟨(R Z2637 u52 52),(R Z7743 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3864⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5288 u117 117),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R Z1974 u118 118),Z5772,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z2961 121),(R (R Z4375 u29 29) u93 93)⟩,⟨⟨Z1077,(R Z5396 u90 90),Z1077,Z1077⟩,⟨(R u107 Z2216 107),Z6260,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3293 126),(R Z4794 u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R Z5094 u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R Z1445 u84 84),(R (R Z5536 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2437,Z6955,Z2437,Z2437⟩,Z3696⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z5208 u29 29) u93 93),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1762,(R Z5659 u117 117),Z1762,Z1762⟩,Z2744,Z3992⟩,⟨⟨(R u65 Z851 65),(R Z5320 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2023 71),Z5837,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3031 57),(R (R Z4419 u29 29) u93 93)⟩,⟨⟨Z1129,(R (R Z5423 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2260,Z6386,Z2260,Z2260⟩,Z3337,(R (R Z4819 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1603 u93 93),(R (R Z5564 u29 29) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7039,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3759⟩,⟨⟨(R u78 Z629 78),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u68 Z1859 68),(R Z5704 u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R u116 Z2909 116) 120),(R Z4184 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5341 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,(R u116 Z3117 116),Z4624⟩,⟨⟨(R u71 Z1174 71),Z5452,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2284,Z6460,Z2284,Z2284⟩,Z3424,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5492,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2346,(R Z6550 u28 28),Z2346,Z2346⟩,Z3564⟩,⟨⟨(R u65 Z430 65),(R Z5155 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1695 65),Z5592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u52 52),(R Z7592 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3824⟩,⟨⟨(R u7 Z725 7),Z5262,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1925,Z5742,Z1925,Z1925⟩,(R u121 Z2949 121),(R Z4291 u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5369 u90 90) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2159,Z6192,Z2159,Z2159⟩,Z3211,Z4778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5077 u84 84) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1390,(R (R Z5521 u29 29) u93 93),Z1390,Z1390⟩,⟨(R u126 Z2391 126),Z6656,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3641⟩,⟨⟨(R Z519 u43 43),(R Z5193 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1749,Z5630,Z1749,Z1749⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7765 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3874⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5296,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2965,(R (R Z4384 u29 29) u93 93)⟩,⟨⟨Z1088,(R Z5401 u90 90),Z1088,Z1088⟩,⟨(R u107 Z2238 107),Z6284,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3303 126),Z4802⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5098 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5541 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2441,Z6976,Z2441,Z2441⟩,Z3710⟩,⟨⟨(R u68 Z581 68),Z5215,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1787 u43 43),Z5670,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u62 Z2781 62),Z4004⟩,⟨⟨Z859,(R (R (R Z5327 u29 29) u90 90) u93 93),Z859,Z859⟩,⟨(R Z2053 u56 56),Z5846,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u121 Z3048 121),Z4524⟩,⟨⟨(R u7 Z1145 7),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2269 107),(R Z6409 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3375,(R (R Z4824 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5119 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2501,(R Z7217 u28 28),Z2501,Z2501⟩,Z3775⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z5236,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5711,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z4197 u29 29) u93 93)⟩,⟨⟨(R Z915 u90 90),(R Z5346 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2115 121),(R Z6076 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z3130 57) 62),Z4652⟩,⟨⟨Z1193,Z5458,Z1193,Z1193⟩,⟨Z2297,Z6480,Z2297,Z2297⟩,Z3437,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5063 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),(R Z5499 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),(R Z6556 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572⟩,⟨⟨Z450,(R Z5167 u84 84),Z450,Z450⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R Z7633 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3840⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5269,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1937,(R Z5749 u117 117),Z1937,Z1937⟩,(R u121 Z2953 121),(R Z4311 u90 90)⟩,⟨⟨Z1030,(R Z5375 u90 90),Z1030,Z1030⟩,⟨Z2171,Z6212,Z2171,Z2171⟩,(R Z3234 u64 64),(R Z4784 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5083 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1426,(R (R Z5526 u29 29) u93 93),Z1426,Z1426⟩,⟨Z2404,Z6688,Z2404,Z2404⟩,Z3647⟩,⟨⟨(R u107 Z538 107),(R Z5197 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1753,Z5636,Z1753,Z1753⟩,(R u120 (R u116 Z2698 116) 120),Z3878⟩,⟨⟨(R u1 Z817 1),Z5302,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R Z5785 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z1103,(R Z5407 u90 90),Z1103,Z1103⟩,⟨Z2242,(R Z6362 u28 28),Z2242,Z2242⟩,Z3317,Z4807⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1586,(R (R Z5546 u29 29) u93 93),Z1586,Z1586⟩,⟨Z2451,(R Z6993 u28 28),Z2451,Z2451⟩,Z3729⟩,⟨⟨(R u68 Z586 68),(R (R Z5222 u29 29) u93 93),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1819,Z5687,Z1819,Z1819⟩,Z2825,(R Z4124 u84 84)⟩,⟨⟨Z875,(R (R (R Z5332 u29 29) u90 90) u93 93),Z875,Z875⟩,⟨(R u120 Z2059 120),(R Z5858 u117 117),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 (R u107 Z3058 107) 121),Z4548⟩,⟨⟨(R u71 Z1158 71),Z5433,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2273 107),Z6416,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3385,Z4831⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5123 u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u80 Z1635 80),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2515 57),Z7508,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨(R u78 Z684 78),Z5241,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1885,Z5716,Z1885,Z1885⟩,(R u57 Z2936 57),Z4224⟩,⟨⟨Z922,(R Z5353 u90 90),Z922,Z922⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6092,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 Z3191 62),Z4691⟩,⟨⟨(R u120 Z1223 120),Z5463,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2313,Z6500,Z2313,Z2313⟩,Z3505,Z4867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4887,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1276 121),(R Z5469 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6524,Z2332,Z2332⟩,Z3521⟩,⟨⟨(R u7 Z344 7),(R Z5146 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u80 Z1649 80),(R (R Z5580 u29 29) u93 93),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),Z7563,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z5251,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1902,Z5730,Z1902,Z1902⟩,(R u57 Z2942 57),(R (R (R Z4260 u29 29) u90 90) u93 93)⟩,⟨⟨Z943,(R Z5361 u90 90),Z943,Z943⟩,⟨Z2141,Z6120,Z2141,Z2141⟩,(R u126 Z3200 126),(R Z4767 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5069 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1372,(R (R Z5513 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6584,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨(R u78 Z473 78),(R Z5178 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1729,Z5611,Z1729,Z1729⟩,⟨Z2632,(R Z7735 u28 28),Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u71 Z749 71),Z5276,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1957,Z5767,Z1957,Z1957⟩,(R u121 Z2958 121),Z4347⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5390 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2186,Z6248,Z2186,Z2186⟩,Z3260,(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84),(R Z5090 u84 84),(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5532 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),Z6929,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3675⟩,⟨⟨(R u80 Z573 80),(R (R Z5204 u90 90) u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1759,(R Z5648 u117 117),Z1759,Z1759⟩,Z2722,Z3883⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2013 71),(R Z5828 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3020 57),(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R Z1126 u118 118),(R (R Z5419 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2257,(R Z6374 u99 99),Z2257,Z2257⟩,Z3325,(R (R Z4815 u29 29) u93 93)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5110 u29 29) u84 84) u93 93),Z270,Z270⟩,⟨(R Z1600 u93 93),(R (R Z5560 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7026,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3739⟩,⟨⟨Z599,(R (R Z5228 u29 29) u93 93),Z599,Z599⟩,⟨(R u116 Z1856 116),Z5696,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u120 Z2859 120),(R Z4160 u84 84)⟩,⟨⟨Z887,(R (R (R Z5338 u29 29) u90 90) u93 93),Z887,Z887⟩,⟨(R u120 Z2070 120),Z6046,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4576 u117 117)⟩,⟨⟨(R u71 Z1169 71),Z5447,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2278 107),Z6448,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3417,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4900 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5488,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2342,(R Z6538 u28 28),Z2342,Z2342⟩,Z3534⟩,⟨⟨(R u1 Z398 1),(R Z5151 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1672 1),Z5588,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2579,(R Z7589 u28 28),Z2579,Z2579⟩,Z3808⟩,⟨⟨(R u7 Z719 7),Z5258,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1922 u117 117),Z5736,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z2946 57),(R Z4272 u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5366 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2149,Z6160,Z2149,Z2149⟩,(R u126 Z3206 126),Z4774⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1386,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1386,Z1386⟩,⟨(R u126 Z2386 126),(R Z6632 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨Z493,(R Z5186 u84 84),Z493,Z493⟩,⟨Z1743,Z5625,Z1743,Z1743⟩,⟨(R u116 Z2643 116),(R Z7754 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3866⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5291,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R Z1975 u118 118),Z5773,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2962 121),(R (R Z4379 u29 29) u93 93)⟩,⟨⟨Z1079,(R Z5397 u90 90),Z1079,Z1079⟩,⟨(R u107 Z2222 107),(R Z6268 u99 99),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3294 126),(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R Z5095 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5537 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2438 107),(R Z6961 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3703⟩,⟨⟨(R u80 Z578 80),Z5211,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1763,Z5662,Z1763,Z1763⟩,Z2745,(R (R Z3995 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5321 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,Z5838,Z2030,Z2030⟩,(R u57 Z3033 57),Z4488⟩,⟨⟨(R u7 Z1135 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,Z6400,Z2261,Z2261⟩,Z3339,(R (R Z4820 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5115 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1604,(R (R Z5565 u29 29) u93 93),Z1604,Z1604⟩,⟨Z2482,Z7082,Z2482,Z2482⟩,Z3760⟩,⟨⟨(R u78 Z632 78),(R (R Z5233 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5707,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4187 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5342 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z6060,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3120,Z4627⟩,⟨⟨(R u71 Z1175 71),Z5453,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2287,(R Z6468 u99 99),Z2287,Z2287⟩,Z3425,Z4852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5060 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2347,(R Z6552 u28 28),Z2347,Z2347⟩,Z3566⟩,⟨⟨(R u65 Z431 65),(R Z5156 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,(R Z7593 u28 28),Z2585,Z2585⟩,Z3830⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5264 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1928,(R Z5743 u117 117),Z1928,Z1928⟩,(R u121 Z2950 121),(R Z4292 u90 90)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z5371 u90 90),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2160,(R Z6196 u28 28),Z2160,Z2160⟩,Z3231,Z4779⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5078 u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1391,(R (R Z5522 u29 29) u93 93),Z1391,Z1391⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6664,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3642⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1750,Z5632,Z1750,Z1750⟩,⟨(R u116 Z2694 116),Z7803,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3875⟩,⟨⟨(R u80 (R Z809 u72 72) 80),Z5297,(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R Z1097 u30 30),(R Z5402 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6292,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,(R u126 (R u120 Z3304 120) 126),Z4803⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5100 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,(R (R Z5543 u29 29) u93 93),Z1553,Z1553⟩,⟨Z2443,Z6978,Z2443,Z2443⟩,Z3712⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z5216,(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R Z1790 u43 43),Z5671,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u62 Z2789 62),Z4020⟩,⟨⟨Z864,(R (R (R Z5328 u29 29) u90 90) u93 93),Z864,Z864⟩,⟨(R Z2055 u56 56),Z5852,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z3055 121),Z4528⟩,⟨⟨(R u7 Z1146 7),(R (R Z5429 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2270 107),(R Z6410 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3380,(R (R Z4825 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5120 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5570 u29 29) u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z7322 u28 28),Z2507,Z2507⟩,Z3776⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5237,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5712,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5347 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z3151 121) 126),Z4668⟩,⟨⟨Z1203,Z5459,Z1203,Z1203⟩,⟨Z2300,Z6484,Z2300,Z2300⟩,Z3441,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5065 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),Z5502,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6560 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3575⟩,⟨⟨Z456,(R Z5171 u84 84),Z456,Z456⟩,⟨Z1720,(R Z5604 u117 117),Z1720,Z1720⟩,⟨(R Z2611 u118 118),(R Z7648 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩,⟨⟨(R u71 Z742 71),Z5270,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1943,Z5761,Z1943,Z1943⟩,(R u121 Z2954 121),(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R Z1044 u29 29),(R Z5376 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2173,Z6216,Z2173,Z2173⟩,Z3256,(R (R (R Z4785 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,(R (R Z5527 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2415,Z6708,Z2415,Z2415⟩,Z3649⟩,⟨⟨(R Z540 u67 67),(R Z5198 u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1755,(R Z5639 u117 117),Z1755,Z1755⟩,(R u120 (R u116 Z2703 116) 120),Z3879⟩,⟨⟨(R u1 Z819 1),(R Z5303 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1996 7),Z5788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨Z1105,(R Z5411 u90 90),Z1105,Z1105⟩,⟨Z2253,(R Z6363 u28 28),Z2253,Z2253⟩,Z3319,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1588,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1588,Z1588⟩,⟨Z2454,(R Z6995 u28 28),Z2454,Z2454⟩,Z3733⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z5223 u29 29) u93 93),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1820,(R Z5689 u117 117),Z1820,Z1820⟩,Z2836,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z877,(R (R (R Z5333 u29 29) u90 90) u93 93),Z877,Z877⟩,⟨Z2061,(R Z5859 u117 117),Z2061,Z2061⟩,(R u121 Z3059 121),Z4551⟩,⟨⟨(R u71 Z1161 71),Z5435,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2274 107),(R Z6424 u99 99),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3388,Z4832⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5140 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1637,(R (R Z5575 u29 29) u93 93),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z7512 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨(R u78 Z687 78),Z5242,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1893,Z5725,Z1893,Z1893⟩,(R u57 Z2938 57),(R Z4240 u117 117)⟩,⟨⟨Z926,(R Z5355 u90 90),Z926,Z926⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6100,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4719 u117 117)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z5465,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2316,Z6504,Z2316,Z2316⟩,Z3509,Z4878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4889,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1277 121),Z5471,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6532,Z2334,Z2334⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R Z5147 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1654,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1654,Z1654⟩,⟨(R Z2556 u117 117),(R Z7568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3803⟩,⟨⟨(R u78 Z695 78),(R Z5254 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,(R u57 Z2943 57),(R Z4263 u90 90)⟩,⟨⟨Z958,(R Z5362 u90 90),Z958,Z958⟩,⟨Z2143,Z6128,Z2143,Z2143⟩,(R u126 Z3202 126),Z4769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5071 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1373,(R (R Z5514 u29 29) u93 93),Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6588,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨(R u78 Z479 78),(R (R Z5179 u84 84) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1732,(R Z5613 u117 117),Z1732,Z1732⟩,⟨(R Z2634 u52 52),(R Z7737 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3862⟩,⟨⟨(R u71 Z751 71),Z5285,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1971 u118 118),Z5768,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2959 121),Z4364⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5391 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,(R u126 Z3291 126),(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u72 72),(R Z5091 u84 84),(R (R u68 (R Z189 u67 67) 68) u72 72),(R (R u68 (R Z189 u67 67) 68) u72 72)⟩,⟨(R Z1443 u90 90),(R (R Z5534 u29 29) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2433 107),Z6931,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3689⟩,⟨⟨(R u68 Z574 68),(R Z5206 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1760,Z5652,Z1760,Z1760⟩,Z2735,Z3886⟩,⟨⟨(R u65 Z847 65),(R Z5316 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),(R Z5833 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57),(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5420 u29 29) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2258,Z6380,Z2258,Z2258⟩,Z3326,(R (R Z4816 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1601 u93 93),(R (R Z5561 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7031,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3755⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5229 u29 29) u93 93),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u68 Z1857 68),(R Z5698 u117 117),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2860 120),(R Z4168 u84 84)⟩,⟨⟨Z897,(R (R (R Z5339 u29 29) u90 90) u93 93),Z897,Z897⟩,⟨(R u120 Z2073 120),Z6048,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R (R Z3094 u28 28) u64 64),Z4585⟩,⟨⟨(R u71 Z1171 71),Z5448,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2279,Z6452,Z2279,Z2279⟩,Z3420,Z4847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5057 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5489,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2344,(R (R Z6542 u28 28) u99 99),Z2344,Z2344⟩,Z3545⟩,⟨⟨(R u65 Z415 65),(R Z5152 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1692 65),Z5590,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u52 52),(R (R Z7590 u28 28) u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3821⟩,⟨⟨(R u7 Z722 7),Z5260,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1923 u117 117),(R Z5739 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z2947 57),(R Z4284 u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5367 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2151,Z6172,Z2151,Z2151⟩,(R u126 Z3209 126),Z4776⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5075 u84 84) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1388,(R (R Z5519 u29 29) u93 93),Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R Z6636 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3632⟩,⟨⟨(R Z515 u43 43),(R (R Z5189 u84 84) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1744,Z5626,Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z7755 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3868⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5292,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R Z1976 u118 118),Z5774,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2963 121),(R (R Z4380 u29 29) u93 93)⟩,⟨⟨Z1082,(R Z5398 u90 90),Z1082,Z1082⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6272,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,(R u126 (R u120 Z3301 120) 126),(R (R Z4799 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5096 u84 84),Z194,Z194⟩,⟨(R u126 Z1541 126),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2439 107),Z6965,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3707⟩,⟨⟨(R u80 Z579 80),Z5212,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1764,Z5666,Z1764,Z1764⟩,(R u62 Z2777 62),(R (R Z3996 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5325 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2041,(R Z5839 u117 117),Z2041,Z2041⟩,(R u121 Z3045 121),Z4516⟩,⟨⟨(R u7 Z1137 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,Z6404,Z2262,Z2262⟩,Z3341,(R (R Z4821 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5116 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1605 u93 93),(R (R Z5566 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u80 Z2487 80),Z7086,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3762⟩,⟨⟨(R Z651 u93 93),(R (R Z5234 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u116 Z1861 116),Z5709,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4191 u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5344 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2105 u43 43),(R Z6062 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u62 (R u57 Z3125 57) 62),Z4628⟩,⟨⟨Z1177,Z5454,Z1177,Z1177⟩,⟨Z2294,Z6472,Z2294,Z2294⟩,Z3427,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5061 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,(R Z5495 u117 117),Z1358,Z1358⟩,⟨Z2348,(R Z6554 u28 28),Z2348,Z2348⟩,Z3568⟩,⟨⟨Z436,(R Z5165 u84 84),Z436,Z436⟩,⟨(R u65 Z1704 65),Z5597,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u52 52),(R Z7594 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3833⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5266,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1931,Z5746,Z1931,Z1931⟩,(R u121 Z2951 121),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5372 u90 90),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z2161,Z6200,Z2161,Z2161⟩,(R Z3232 u64 64),Z4782⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5080 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1392,(R (R Z5524 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6672,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3644⟩,⟨⟨(R u107 Z529 107),(R Z5195 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1751,Z5633,Z1751,Z1751⟩,⟨(R u116 Z2695 116),Z7808,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3876⟩,⟨⟨Z811,(R Z5299 u117 117),Z811,Z811⟩,⟨(R u7 Z1990 7),(R Z5779 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R Z1101 u30 30),(R Z5403 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6356,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,(R u126 (R u120 Z3305 120) 126),Z4805⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1560,(R (R Z5544 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u107 Z2444 107),(R Z6982 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3713⟩,⟨⟨(R u80 Z584 80),(R Z5218 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1791 u43 43),(R Z5683 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2790 62),Z4024⟩,⟨⟨Z869,(R (R (R Z5329 u29 29) u90 90) u93 93),Z869,Z869⟩,⟨Z2057,Z5855,Z2057,Z2057⟩,(R u121 (R u107 Z3056 107) 121),(R Z4539 u117 117)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5430 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2271 107),(R Z6411 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3382,Z4826⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5121 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5571 u29 29) u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7491 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z5239,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1871,(R Z5713 u117 117),Z1871,Z1871⟩,(R u120 Z2924 120),(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z917,(R Z5350 u90 90),Z917,Z917⟩,⟨(R u121 Z2119 121),Z6084,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4679 u117 117)⟩,⟨⟨(R u120 Z1212 120),(R Z5460 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2304,Z6492,Z2304,Z2304⟩,Z3443,(R Z4864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5066 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1365 u28 28),(R (R Z5509 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2360 62),(R Z6568 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3579⟩,⟨⟨Z460,(R Z5172 u84 84),Z460,Z460⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨Z2613,(R Z7688 u28 28),Z2613,Z2613⟩,Z3858⟩,⟨⟨(R u71 Z745 71),Z5271,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1945,Z5763,Z1945,Z1945⟩,(R u121 Z2955 121),(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R Z1070 u93 93),(R Z5377 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2177,Z6232,Z2177,Z2177⟩,Z3257,(R Z4787 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5086 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1430,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1430,Z1430⟩,⟨(R Z2423 u43 43),Z6920,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3654⟩,⟨⟨Z546,(R Z5200 u90 90),Z546,Z546⟩,⟨Z1756,Z5642,Z1756,Z1756⟩,(R u120 (R u116 Z2704 116) 120),Z3880⟩,⟨⟨(R u1 Z823 1),Z5306,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z5821,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z1114,(R (R Z5414 u90 90) u117 117),Z1114,Z1114⟩,⟨Z2254,(R Z6364 u28 28),Z2254,Z2254⟩,Z3321,Z4812⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1589,(R (R Z5549 u29 29) u93 93),Z1589,Z1589⟩,⟨Z2455,(R Z6996 u28 28),Z2455,Z2455⟩,Z3735⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z5224 u29 29) u93 93),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1823,Z5691,Z1823,Z1823⟩,(R Z2848 u56 56),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z879,(R (R (R Z5334 u29 29) u90 90) u93 93),Z879,Z879⟩,⟨(R u120 Z2062 120),(R Z5865 u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 (R u107 Z3060 107) 121),Z4559⟩,⟨⟨(R u71 Z1163 71),Z5436,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2275 107),Z6428,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3412,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R Z5141 u84 84),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u80 Z1638 80),(R (R Z5576 u29 29) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2541 121),Z7518,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3786⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z5243 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1894,Z5726,Z1894,Z1894⟩,(R u57 Z2939 57),Z4248⟩,⟨⟨Z932,(R Z5356 u90 90),Z932,Z932⟩,⟨(R u121 Z2128 121),Z6104,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3195 126),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨Z1235,Z5466,Z1235,Z1235⟩,⟨Z2319,Z6512,Z2319,Z2319⟩,Z3512,Z4883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21719 ok21719)
