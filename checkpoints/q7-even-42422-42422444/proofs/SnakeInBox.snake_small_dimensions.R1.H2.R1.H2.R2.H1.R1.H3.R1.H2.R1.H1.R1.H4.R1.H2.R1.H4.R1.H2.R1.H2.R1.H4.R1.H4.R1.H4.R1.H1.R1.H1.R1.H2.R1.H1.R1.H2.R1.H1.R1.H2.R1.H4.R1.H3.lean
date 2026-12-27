import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 15301640216) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 8265042165009354391606) (lf 127008023044291) (lf 127008023044291)) (node (lf 1008928926708908190) (lf 7674755338759085572108) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 109960827576454) (lf 3391835) (lf 109960827576454) (lf 109960827576454)) (node (lf 90673421238059478307602444) (lf 125351842578456) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 9150503904843137646664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 8191210137324945391642) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456909) (lf 123154631229464) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 8043744272225569259548) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008921229322191048) (lf 8486529211176512684116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856897103) (lf 7453340383171314171946) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 8043618171440365453450) (lf 1026915282369413164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750240546976) (lf 119861129461846) (lf 140750240546976) (lf 140750240546976)) (node (lf 12691792315561036808216) (lf 828753600028393480) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 761917))) (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 1008906378532012056) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 8265105215404137693238) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214564942032) (lf 7305649325995941199894) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 6715389547731715719196) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 9150566955237920948296) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 999900283084193824) (lf 1908841) (lf 1908841))) (node (node (lf 10403111059) (lf 85771236016156) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 1116978477548830748) (lf 16711622839) (lf 16711622839)) (node (lf 14430134467) (lf 8486511200076538052698) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992432) (lf 999906881764573252) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805813389) (lf 963880280480464968) (lf 10805813389) (lf 10805813389)) (node (lf 8338874188302428700867) (lf 15301738596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245066955) (lf 7674728314962298044424) (lf 122610245066955) (lf 122610245066955)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 981894675969933336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 9150485882748046737466) (lf 128106595147913) (lf 128106595147913)) (node (lf 15504007331) (lf 7674728322658879438870) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 7379535384781250838556) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 954875278705459276) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093924) (lf 7453277329477995986980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 84022336846697872777953286) (lf 14630469643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454618) (lf 136351656640566) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976631447) (lf 909817292534661156) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 8191264200311683235902) (lf 991349) (lf 991349))) (node (node (lf 10805829783) (lf 1117009265149542484) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 8412616112101741101100) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510321693) (lf 8191029985643268849676) (lf 6510321693) (lf 6510321693)) (lf 3178765))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 1026937269984591896) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 8265123232001670463546) (lf 13893214411) (lf 13893214411)) (node (lf 1062977070778040516) (lf 6272640667264605274138) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695903) (lf 3441023) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 9150485866255372320796) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434569) (lf 9150611993433217990732) (lf 62127843434569) (lf 62127843434569)) (node (lf 130857051963562) (lf 936849888703545382) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 32437539397651) (lf 16644137080) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819292319) (lf 13422690376) (lf 12819292319) (lf 12819292319)) (node (lf 6510272585) (lf 8559964864919107715080) (lf 6510272585) (lf 6510272585)) (lf 16712130743)) (node (node (lf 10625756950164884619280) (lf 136348770959472) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 981879284283686956) (lf 1630279) (lf 1630279)) (node (lf 53332690034767) (lf 8560054939110678544396) (lf 53332690034767) (lf 53332690034767)) (lf 3293463)))) (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 900814488306286616) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 7822338321638029361206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338141) (lf 6272586621870053474326) (lf 6510338141) (lf 6510338141))) (node (node (lf 221195) (lf 3244383) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 100066027552796) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 8412670170690432434248) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407143526599) (lf 7674755346455666966554) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940553) (lf 136348502523928) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 8412697168098940895260) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322158224) (lf 1117009263874408532) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449927759) (lf 8191264189316566958122) (lf 7449927759) (lf 7449927759))) (node (node (lf 33537319477275) (lf 918834388870463542) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 14362214486) (lf 4765294659) (lf 4765294659)) (node (lf 12691900407449651839000) (lf 7305676339897124077576) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 1941725))) (node (node (node (lf 1204363) (lf 3408183) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 918836583665713176) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 8412724203990356328502) (lf 7047028805) (lf 7047028805)) (node (lf 1153045214564843680) (lf 7305676347593705472022) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 8486276978811053899804) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 9150593976835685220424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 7453376406470775062560) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 12482723851) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 112161729380396) (lf 34638710399003) (lf 34638710399003)) (node (lf 8043744303020015894674) (lf 9150612001129799385178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 999907981276201030) (lf 974931) (lf 974931))) (node (node (lf 1302559) (lf 109960491827272) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 16643981424) (lf 46734412161093) (lf 46734412161093)) (node (lf 999920078253867210) (lf 7674737322161552801800) (lf 999920078253867210) (lf 999920078253867210)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 3162439) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 109958679560216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 8486421110491804434490) (lf 128107132035209) (lf 128107132035209)) (node (lf 57731139018789) (lf 8560181045397803286550) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 8043618171436002656284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966989007) (lf 9150548943038434689100) (lf 14966989007) (lf 14966989007)) (node (lf 136355080077512) (lf 7453367401470543560740) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 118209782145171) (lf 15033171979) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 119859250413626) (lf 4094124061) (lf 4094124061)) (node (lf 135804653068439) (lf 7305541231908302716936) (lf 135804653068439) (lf 135804653068439)) (node (lf 991351) (lf 8191246189211708604484) (lf 991351) (lf 991351))) (node (node (lf 12819095707) (lf 1117010364392734806) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 918828889500385324) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305051) (lf 6493947545257412608012) (lf 15101305051) (lf 15101305051)) (lf 3293453))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1008923970718318616) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 8412724206189379584058) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070777794724) (lf 828755800259641370) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1140957193) (lf 1105944) (lf 1140957193) (lf 1140957193)) (node (lf 12416606373) (lf 8265060165114212745244) (lf 12416606373) (lf 12416606373)) (node (lf 101553310987325458780586000) (lf 8265105231896812109908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194605) (lf 7453340380972290916390) (lf 7584194605) (lf 7584194605))) (node (node (lf 85232590957989897477251082) (lf 918828887084204043) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308721) (lf 123158993305676) (lf 12819308721) (lf 12819308721)) (node (lf 5839069209) (lf 828747002958528520) (lf 5839069209) (lf 5839069209)) (lf 1117028512710705334)) (node (node (lf 10805813393) (lf 963856087935844376) (lf 10805813393) (lf 10805813393)) (node (lf 56630151012419) (lf 8486529189186280128556) (lf 56630151012419) (lf 56630151012419)) (node (lf 52232909938767) (lf 855785093665898508) (lf 52232909938767) (lf 52232909938767)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1008900880973791256) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 8486421108292781178934) (lf 4899528773) (lf 4899528773)) (node (lf 6510223393) (lf 7453178242589612261398) (lf 6510223393) (lf 6510223393))) (node (node (lf 1269899) (lf 3408225) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 8043744296414825070664) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726941351) (lf 7453223284083444187168) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7674638256168252833928) (lf 774704907143184412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 8412724189696705167388) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107603027) (lf 9150566962934502342742) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 7453376415266868084784) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020239958042) (lf 1008906381418037302) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 52232909840411) (lf 882806691161735176) (lf 52232909840411) (lf 52232909840411)) (lf 210014640652350))) (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1008908577555300376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436416009) (lf 1026920778115612726) (lf 5436416009) (lf 5436416009)) (node (lf 6778806307) (lf 891813891356016662) (lf 6778806307) (lf 6778806307))) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 7379517370382741323804) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 1035937872975020104) (lf 5436465227) (lf 5436465227)) (node (lf 62129454227529) (lf 8781559994178788212768) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1286277) (lf 13691347020) (lf 1286277) (lf 1286277)) (node (lf 11584834534455804051482) (lf 125355869110316) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804037) (lf 1035951067114553440) (lf 14832804037) (lf 14832804037)) (node (lf 13651122103079349665842) (lf 1044946176573243466) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6375612447) (lf 112159246647372) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115943860034904130) (lf 7379535393577343860780) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 999919527894007962) (lf 8191264170624869285896) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 1008918473160097816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044945627757707400) (lf 8265096210403906191418) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 107598678076773038304034852) (lf 8191291199919214952470) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 7527172387765978988572) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 981896876469731404) (lf 16040714443) (lf 16040714443)) (node (lf 15906463915) (lf 828755801064947750) (lf 15906463915) (lf 15906463915))) (node (node (lf 963870385950048390) (lf 15436144742) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228341815) (lf 12483166266) (lf 4228341815) (lf 4228341815)) (node (lf 1108007568553951382) (lf 6051207670890045292552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 8560226107782356140102) (lf 974951) (lf 974951))) (node (node (lf 14966841503) (lf 1117012563684425818) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 8412670155297269645356) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305045) (lf 8560009903114404757516) (lf 15101305045) (lf 15101305045)) (lf 3244303))) (node (node (node (lf 9740205138888510980100) (lf 3424597) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 1117010363385823256) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921925) (lf 1026922977138868282) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808136231) (lf 828759098794573850) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731785) (lf 100064886702104) (lf 2214731785) (lf 2214731785)) (node (lf 12349489316) (lf 9150503880653881835548) (lf 12349489316) (lf 12349489316)) (node (lf 101553901350691461164236816) (lf 8412697198885266473044) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941733) (lf 7674755353052736733222) (lf 1941733) (lf 1941733))) (node (node (lf 102814874558611) (lf 963864887317676076) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542897) (lf 136353133035596) (lf 17248542897) (lf 17248542897)) (node (lf 6510256153) (lf 8781343808202534502408) (lf 6510256153) (lf 6510256153)) (lf 141303956185273)) (node (node (lf 1008894837821505680) (lf 11543085080) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 1116987273641852972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025195735) (lf 999900281742016524) (lf 123710025195735) (lf 123710025195735)) (lf 3391773)))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1106053) (lf 1106053)) (node (lf 1315106069726666756) (lf 1116987273641295896) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 57729796874311) (lf 8265096208204882935862) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025113761) (lf 7453205264187376533526) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 42334217674757) (lf 3391845) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062944631225090188) (lf 125354795368476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 9150548940839411433544) (lf 114912724033677) (lf 114912724033677)) (node (lf 8781695141208057757862) (lf 7453250305681208459296) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1237139) (lf 981870490002604060) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 8486529180390187106332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698586323) (lf 9150593984532266614870) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 1044939579503476798) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805813403) (lf 918836587893719098) (lf 10805813403) (lf 10805813403)) (node (lf 14161600707) (lf 126458870415456) (lf 14161600707) (lf 14161600707)) (node (lf 12765561280206010400794) (lf 999900281473581064) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 17249018081))) (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 1116994970222805016) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 7896107285733515526202) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369789635) (lf 1071957876451164182) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046286980976582794) (lf 3424627) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8264961085922410414108) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 8043735291414593568844) (lf 5302214727) (lf 5302214727)) (node (lf 128108608659657) (lf 7453232293481722200100) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 116558702723204) (lf 14362402902) (lf 116558702723204) (lf 116558702723204)) (node (lf 105015911276699) (lf 119858981978166) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376054807) (lf 1117019159479058534) (lf 6376054807) (lf 6376054807)) (node (lf 1859795) (lf 1071984267011932264) (lf 1859795) (lf 1859795))) (node (node (lf 4228112407) (lf 981901276328181844) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 8486340038001930223660) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869901) (lf 828744804203675660) (lf 6241869901) (lf 6241869901)) (lf 3227913))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1117004865827602456) (lf 11611234467) (lf 11611234467)) (node (lf 99739700883462732043010058) (lf 9150539925943575281722) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307766132933) (lf 8560009910810986151962) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1302663) (lf 3539325) (lf 1302663) (lf 1302663)) (node (lf 1532083) (lf 8265042150715703230492) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 1008918474234003532) (lf 1712209) (lf 1712209)) (node (lf 130857723248842) (lf 855785095410728998) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214797335) (lf 1138800) (lf 2214797335) (lf 2214797335)) (node (lf 12819325111) (lf 117661166649416) (lf 12819325111) (lf 12819325111)) (node (lf 6510272597) (lf 828744803935240200) (lf 6510272597) (lf 6510272597)) (lf 7986798647)) (node (node (lf 53328528777241) (lf 125351842578443) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 8265105209906579554348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 828753600296828940) (lf 14832803997) (lf 14832803997)) (lf 3162391))) (node (node (node (lf 79174032212100) (lf 3227993) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350157) (lf 1035951066443415576) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 8265060189303468556360) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777123) (lf 936849887898239002) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436088337) (lf 116557561364504) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 8412670146501176623132) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085556937) (lf 8412724220483030745172) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906676909) (lf 891813892698193962) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868947) (lf 981879286095626284) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248493729) (lf 125358553464916) (lf 17248493729) (lf 17248493729)) (node (lf 8120967241) (lf 6272631650169745866760) (lf 8120967241) (lf 8120967241)) (lf 136905708339384)) (node (node (lf 2886000675) (lf 14227767320) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 9150422830154240180278) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025162911) (lf 7453367388276404027404) (lf 123710025162911) (lf 123710025162911)) (lf 3211553))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 15435874328) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 8412616117599299239990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1008928926440472734) (lf 8560199054298754662412) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 109960827576452) (lf 3440987) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 1117018059967332376) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 7896161336625625464904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777063) (lf 8560172040397571784730) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14026940557) (lf 125353386082328) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 8265105201110486532124) (lf 105015777091751) (lf 105015777091751)) (node (lf 8265082710607389065360) (lf 1026937270790029396) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856897071) (lf 7453367404769078444074) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043618172539877081226) (lf 94565516541963) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140750240481440) (lf 123159664394326) (lf 140750240481440) (lf 140750240481440)) (node (lf 12691900407449786155032) (lf 7305658325498614562824) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1711431637323710524))) (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 100063074762776) (lf 15369347237) (lf 15369347237)) (node (lf 5436416069) (lf 9150548930943806783542) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976714698912) (lf 7453223278585886048278) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81000834017453136398098442) (lf 3408231) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 7379472334386467536924) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 8412724213885960978504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243941) (lf 1044936279357980704) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013723795) (lf 1116978478823964700) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 100067101294636) (lf 16711622839) (lf 16711622839)) (node (lf 14430134419) (lf 1008926170815397978) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 1044942878038360132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14832378013) (lf 981894679258415176) (lf 14832378013) (lf 14832378013)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 122610245066907) (lf 8191237149027105013768) (lf 122610245066907) (lf 122610245066907)) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1008916274136809496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 7822338323837052616762) (lf 128107132035269) (lf 128107132035269)) (node (lf 1859779) (lf 8560172038198548529174) (lf 1859779) (lf 1859779))) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 7527109337371195686940) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 128108541542600) (lf 8560081973902582349860) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517438318590189256710) (lf 14630871130) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155389082) (lf 109963645616186) (lf 104466155389082) (lf 104466155389082)) (node (lf 118211661586583) (lf 101166210785318) (lf 118211661586583) (lf 118211661586583)) (node (lf 958565) (lf 8560199081786545356862) (lf 958565) (lf 958565))) (node (node (lf 12819112095) (lf 981902375839809622) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 900814490990870572) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 8559964867118130970636) (lf 6241820749) (lf 6241820749)) (lf 3195149))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 12550758563) (lf 1035944469373550616) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 8412697184591615311930) (lf 13758980291) (lf 13758980291)) (node (lf 1062977070778040484) (lf 828753601236353050) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 7822338307344378200092) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1035940071998275660) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941613) (lf 999900283486847014) (lf 1941613) (lf 1941613))) (node (node (lf 50031738724379) (lf 819749693805658123) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 136352864600136) (lf 105015911309487) (lf 105015911309487)) (node (lf 8120967255) (lf 8781325793804024987656) (lf 8120967255) (lf 8120967255)) (lf 16577781975)) (node (node (lf 10625756950164750401552) (lf 10469212184) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 43435608825923) (lf 8412724198492798189612) (lf 43435608825923) (lf 43435608825923)) (node (lf 6510338139) (lf 7010555458514021908492) (lf 6510338139) (lf 6510338139)) (lf 3326231)))) (node (node (node (node (lf 548871) (lf 3260711) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 954857684640038936) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 8043699250522946633782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338129) (lf 828747003898052630) (lf 6510338129) (lf 6510338129))) (node (node (lf 352267) (lf 3277151) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 102265050841116) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 8486457146985404858440) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143526567) (lf 8191264180520473935898) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879587985) (lf 10469212171) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 8486484144393913319452) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229187940496) (lf 8412697199984778100822) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449927727) (lf 909828291610361904) (lf 7449927727) (lf 7449927727))) (node (node (lf 33537051025421) (lf 954863185889493046) (lf 33537051025421) (lf 33537051025421)) (node (lf 5033730115) (lf 136353804124246) (lf 5033730115) (lf 5033730115)) (node (lf 1794139) (lf 7453250292487068925960) (lf 1794139) (lf 1794139)) (lf 17181802716))) (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 954865381221548056) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899512329) (lf 1008906379606097974) (lf 4899512329) (lf 4899512329)) (node (lf 1153045214430625952) (lf 7453250300183650320406) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 774704905331245084) (lf 4228243495) (lf 4228243495)) (node (lf 8707854107422429315212) (lf 8486529204579442917448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454243913) (lf 8560181050895361425440) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1286291) (lf 12483387450) (lf 1286291) (lf 1286291)) (node (lf 33539064422427) (lf 116559775957036) (lf 33539064422427) (lf 33539064422427)) (node (lf 1744981) (lf 1117012562409291866) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 1044943977549987910) (lf 811091) (lf 811091))) (node (node (lf 2214846491) (lf 981896878281670732) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 6863008545114027376684) (lf 55530505183301) (lf 55530505183301)) (node (lf 999920078253867162) (lf 8191246156226359771144) (lf 999920078253867162) (lf 999920078253867162)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3211591) (lf 13221568645) (lf 13221568645)) (node (lf 10994466657705893576714) (lf 1117002666804314136) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044949476249747652) (lf 918836586081779770) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 107598678076773038304280644) (lf 7674755344256643710998) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 8486340029205837201436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040730831) (lf 8265123241897275113548) (lf 16040730831) (lf 16040730831)) (node (lf 16040960227) (lf 7453376408669798318116) (lf 16040960227) (lf 16040960227))) (node (node (lf 118209782210711) (lf 15301927012) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 123157785346106) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 7453115184498247565320) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 8560181070686570725444) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 1008926172627337306) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 9150503889449974857772) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832853205) (lf 828747003226963980) (lf 14832853205) (lf 14832853205)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1026938369496236056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504387) (lf 8486511182484352008250) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 7010528444612839030810) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 1138712) (lf 2214731789) (lf 2214731789)) (node (lf 1515699) (lf 8412634117704157593628) (lf 1515699) (lf 1515699)) (node (lf 101553901283135817486237712) (lf 8412679184486756958292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693645) (lf 7305793449980110340134) (lf 7315693645) (lf 7315693645))) (node (node (lf 85232590957989897410068490) (lf 918828891312324652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819308705) (lf 125358016593996) (lf 12819308705) (lf 12819308705)) (node (lf 8120885273) (lf 7305604282303086018568) (lf 8120885273) (lf 8120885273)) (lf 2039929)) (node (node (lf 123705863938193) (lf 1008892084880637976) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 1026915280557473836) (lf 56630687883331) (lf 56630687883331)) (node (lf 6376087639) (lf 882806691430170636) (lf 6376087639) (lf 6376087639)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 1315075282931302404) (lf 1026915279751708696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259987013) (lf 918834387058524214) (lf 57729259987013) (lf 57729259987013)) (node (lf 12986944728738600452128) (lf 8559982887014198624278) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1400971) (lf 3490145) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 117658213859356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407143297191) (lf 828753601639006240) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 819740903416971292) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 8486511165991677591580) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933443) (lf 8412724221582542372950) (lf 5704933443) (lf 5704933443)) (node (lf 131407076245678) (lf 7674755358550294872112) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85837127663781805736280076) (lf 1026920779927552054) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 14630649946) (lf 14161584323) (lf 14161584323)) (node (lf 12765570287955625001034) (lf 891813890416492552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 210014640521278))) (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1026922976333217816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9150611981338590085174) (lf 57729796874249) (lf 57729796874249)) (node (lf 6913024067) (lf 909828289865531414) (lf 6913024067) (lf 6913024067))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 7527091322972686172188) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 66527500738633) (lf 8560226086891635212320) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295474309) (lf 14228185172) (lf 14295474309) (lf 14295474309)) (node (lf 11584825526706189451290) (lf 126455380754476) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 120960574963908) (lf 1035953266137808996) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023651) (lf 1044949475108126800) (lf 2023651) (lf 2023651))) (node (node (lf 2080595991) (lf 112157702848523) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 7822257251347178405932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810525) (lf 8781559980984648679432) (lf 1810525) (lf 1810525)) (lf 3383707))) (node (node (node (lf 1351813) (lf 3342663) (lf 1351813) (lf 1351813)) (node (lf 96218878664867) (lf 1026932871938015256) (lf 96218878664867) (lf 96218878664867)) (node (lf 1044949476249747592) (lf 8412670162993851039802) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108474425509) (lf 828750302701420570) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302667) (lf 3441021) (lf 1302667) (lf 1302667)) (node (lf 97318457409680) (lf 7822320292945868685340) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 16040878283) (lf 7453250308979743342630) (lf 16040878283) (lf 16040878283))) (node (node (lf 963870386419851398) (lf 15435874315) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228341791) (lf 136351925076026) (lf 4228341791) (lf 4228341791)) (node (lf 1108003719927611542) (lf 6124994647185017716744) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974935) (lf 8781650089261079969866) (lf 974935) (lf 974935))) (node (node (lf 8191210140627843104918) (lf 123152819290123) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 954857686519414828) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305037) (lf 7010501415318493364236) (lf 15101305037) (lf 15101305037)) (lf 3260687))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 1008926169741606936) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921869) (lf 9150611983537613340730) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798918) (lf 7453277323980437848090) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473609) (lf 102263909990424) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 8486484175180238897236) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941709) (lf 8191264187117543702566) (lf 1941709) (lf 1941709))) (node (node (lf 120407060603027) (lf 963864884028997643) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248542881) (lf 117661971955796) (lf 17248542881) (lf 17248542881)) (node (lf 8120868937) (lf 828750301493461000) (lf 8120868937) (lf 8120868937)) (lf 140754200477928)) (node (node (lf 1335331) (lf 12482723864) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 7379535399074901999670) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025195727) (lf 1044936278015803404) (lf 123710025195727) (lf 123710025195727)) (lf 3490077)))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 900819985864507416) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 8412670160794827784246) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345490593) (lf 7674566193072293806102) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 42334217805837) (lf 3424613) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 126454307012636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 8265123239698251857992) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076843046387410583718) (lf 7453277327278972731424) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269907) (lf 1008892087766876188) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 1026906484464451612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916739) (lf 9150611998930776129622) (lf 14295916739) (lf 14295916739)) (node (lf 62129722695729) (lf 891820490707484740) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88521223397517) (lf 1008908577555300359) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 15033303136) (lf 15235342531) (lf 15235342531)) (node (lf 12765570287405265141786) (lf 1044936277747367944) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 2105593))) (node (node (node (lf 2483101701) (lf 3277119) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 918844280247222296) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 8265042167208377647162) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369789603) (lf 7453340372176197894166) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 8486322014807327686684) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 136904835915977) (lf 7453250307880231714852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237015) (lf 14362001419) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 125356540198966) (lf 105015911211163) (lf 105015911211163)) (node (lf 5839052823) (lf 909801899371872264) (lf 5839052823) (lf 5839052823)) (node (lf 1859763) (lf 7453367415764194721854) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 1008922874092453972) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 837764096207568940) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241869853) (lf 7231799293808627335180) (lf 6241869853) (lf 6241869853)) (lf 3260681))) (node (node (node (lf 73735) (lf 3375437) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 963886874261880856) (lf 12550774955) (lf 12550774955)) (node (lf 12175202411205714526218) (lf 8043744288718243676218) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307766132901) (lf 6272631660065350516762) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433735) (lf 3359103) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 8412616103305648078876) (lf 1466531) (lf 1466531)) (node (lf 44535523156041) (lf 9150593979034708475980) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723248810) (lf 882806693175001126) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1677910025) (lf 16643981319) (lf 1677910025) (lf 1677910025)) (node (lf 12819325103) (lf 123158724870216) (lf 12819325103) (lf 12819325103)) (node (lf 5839167561) (lf 7010438362724686807048) (lf 5839167561) (lf 5839167561)) (lf 7986667575)) (node (node (lf 10625473221738958618640) (lf 1117018061242564708) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670170696942895236) (lf 8412679162496524402732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 7453232280287582666764) (lf 14832738461) (lf 14832738461)) (lf 3211543))) (node (node (node (lf 900799099506311300) (lf 3277145) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124849165) (lf 123152819290136) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 8412634141893413404744) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608643271) (lf 999900282681540634) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436219409) (lf 117656804573208) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161687) (lf 8486457122796149047324) (lf 65425170161687) (lf 65425170161687)) (node (lf 114912724066449) (lf 8486511196778003169364) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906480301) (lf 909828291207708714) (lf 15906480301) (lf 15906480301))) (node (node (lf 6862900449933387776138) (lf 1008900880973791243) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248428193) (lf 126458065109076) (lf 17248428193) (lf 17248428193)) (node (lf 6510157849) (lf 7305649318299359805448) (lf 6510157849) (lf 6510157849)) (lf 140754200363192)) (node (node (lf 6644129827) (lf 14362001432) (lf 6644129827) (lf 6644129827)) (node (lf 127007486189767) (lf 7822320307239519846454) (lf 127007486189767) (lf 127007486189767)) (node (lf 1008928926708973774) (lf 8560172032700990390284) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244321))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 917528) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 900819988549009462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1004422578034032798) (lf 8781559983183671934988) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 126451354222616) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 8043735289215570313288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805324288199) (lf 7453376403172240179226) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715081) (lf 126452897726488) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 9150548916650155622428) (lf 105015777091735) (lf 105015777091735)) (node (lf 941365585509941392) (lf 9150611997831264501844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584211023) (lf 7453376411968333201450) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286173) (lf 94567329038380) (lf 1286173) (lf 1286173)) (node (lf 140749837828256) (lf 125358687682646) (lf 140749837828256) (lf 140749837828256)) (node (lf 12691900401952093700120) (lf 7453232278088559411208) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 2105581))) (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 1116992771199516696) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 8265123229802647207990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564941984) (lf 828753600967917590) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 7822194192156302082076) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 8486511190180933402696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500755045) (lf 7453340377673756033056) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161207443) (lf 11543863340) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 102266124582956) (lf 2039993) (lf 2039993)) (node (lf 14698569923) (lf 9150593986731289870426) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 909835988728627270) (lf 958547) (lf 958547))) (node (node (lf 14832345229) (lf 1008916276754251848) (lf 14832345229) (lf 14832345229)) (node (lf 42336097181763) (lf 15435956326) (lf 42336097181763) (lf 42336097181763)) (node (lf 122610245001371) (lf 8560172030501967134728) (lf 122610245001371) (lf 122610245001371)) (lf 3227907))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1026930672914726936) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 8043699252721969889338) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859747) (lf 7453376400973216923670) (lf 1859747) (lf 1859747))) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 7822257242551085383708) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448523) (lf 8412679180088710447180) (lf 14027448523) (lf 14027448523)) (node (lf 1117020816129425608) (lf 909828290805055524) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 84023517546408279848181766) (lf 15033171975) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816283967642) (lf 116560715481146) (lf 102816283967642) (lf 102816283967642)) (node (lf 135804653068487) (lf 909818392046288934) (lf 135804653068487) (lf 135804653068487)) (node (lf 958549) (lf 7453376426261984362564) (lf 958549) (lf 958549))) (node (node (lf 14966595743) (lf 1008923973335646294) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 9150485875051465343020) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820701) (lf 6051225687487578062860) (lf 6241820701) (lf 6241820701)) (lf 3244301))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 1117009263874179096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 8486484160886587736122) (lf 14698520779) (lf 14698520779)) (node (lf 1044961022799544484) (lf 7453232287984164061210) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 7896125283639350624284) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418185) (lf 9150621000632472748108) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194661) (lf 1044936279760633894) (lf 7584194661) (lf 7584194661))) (node (node (lf 85231410240267290920763402) (lf 819749699509993516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 116561923440716) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510272537) (lf 6272586614173472079880) (lf 6510272537) (lf 6510272537)) (lf 16577781943)) (node (node (lf 123705863954589) (lf 900805692213133336) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630151028807) (lf 1008900882047959084) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338135) (lf 7453277316283856453644) (lf 6510338135) (lf 6510338135)) (lf 3162395)))) (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 963864884028997656) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 6510338081) (lf 7010456384819777716246) (lf 6510338081) (lf 6510338081))) (node (node (lf 614411) (lf 3318163) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 109961632350236) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 954873079682203720) (lf 114912724082829) (lf 114912724082829)) (node (lf 127008828350631) (lf 8560199061995336056858) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027071633) (lf 10470121500) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 981870488190664732) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728595) (lf 8486484176279750525014) (lf 1728595) (lf 1728595)) (node (lf 13503521126143398363182) (lf 7453340386469849055280) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 33537319477261) (lf 963870385144250422) (lf 33537319477261) (lf 33537319477261)) (node (lf 5033746499) (lf 123159932829786) (lf 5033746499) (lf 5033746499)) (node (lf 52233044189211) (lf 7305703361494888349704) (lf 52233044189211) (lf 52233044189211)) (lf 7449862207))) (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 963872580610506776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259970569) (lf 9150593966940080570422) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859683) (lf 7305703369191469744150) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3375473) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898083468) (lf 1026930673720262728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66527500755017) (lf 7674755349754201849888) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295474323) (lf 13422878792) (lf 14295474323) (lf 14295474323)) (node (lf 34638576050203) (lf 119858310889516) (lf 34638576050203) (lf 34638576050203)) (node (lf 12544308438262509879364) (lf 1026943867859796064) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811059) (lf 1071965575314260038) (lf 811059) (lf 811059))) (node (node (lf 2214846487) (lf 1008918476045942860) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 7822239236948668891180) (lf 55531042054213) (lf 55531042054213)) (node (lf 999920078253801626) (lf 8560181037701221892104) (lf 999920078253801626) (lf 999920078253801626)) (lf 3449251))) (node (node (node (lf 1155205) (lf 3227975) (lf 1155205) (lf 1155205)) (node (lf 10994520702001000833034) (lf 954875276826345496) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 936859236700815496) (lf 9150503897146556252218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 107598678076773038304280612) (lf 8191264178321450680342) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1302673) (lf 3375485) (lf 1302673) (lf 1302673)) (node (lf 1369155862660497424) (lf 837755300114546716) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 13893198023) (lf 8412697194487219961932) (lf 13893198023) (lf 13893198023)) (node (lf 16040960203) (lf 8560181053094384680996) (lf 16040960203) (lf 16040960203))) (node (node (lf 819742003734659206) (lf 15301640203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 1108007568553951430) (lf 8559919828922833928200) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 8560226106682844512324) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819095703) (lf 1026940571136852058) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 8043735273822407524396) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197)) (lf 3162383))) (node (node (node (lf 9739988966106397196292) (lf 3375445) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926672416811) (lf 1035945568885194776) (lf 59926672416811) (lf 59926672416811)) (node (lf 8043708269824413548682) (lf 1008908578629353530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029942616103) (lf 7453250302382673575962) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473613) (lf 94567060045848) (lf 3288473613) (lf 3288473613)) (node (lf 1466533) (lf 8486421093999130017820) (lf 1466533) (lf 1466533)) (node (lf 101553901350691461298487312) (lf 9150548947436481200212) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7315693613) (lf 7453367402570055188518) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008792731) (lf 954857684640038923) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248542905) (lf 126457528238156) (lf 17248542905) (lf 17248542905)) (node (lf 6510256201) (lf 7453178234893030866952) (lf 6510256201) (lf 6510256201)) (lf 1693419988264583272)) (node (node (lf 15100813469) (lf 1026906483658555416) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 9150611975841031946284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376087631) (lf 909828289194442764) (lf 6376087631) (lf 6376087631)) (lf 3293467)))) (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 1035922479140667416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 9150503894947532996662) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025212113) (lf 828750302432985110) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1663115) (lf 3514795) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 119857237147676) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301381) (lf 8412679177889687191624) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870068535266394310) (lf 7453232291282698944544) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1812127763) (lf 918820095219302428) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1008892085954936860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619411) (lf 8486511197877514797142) (lf 6107619411) (lf 6107619411)) (node (lf 62129856913489) (lf 8191264192615101841456) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020038606860) (lf 100063074762763) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235326147) (lf 136354072559706) (lf 15235326147) (lf 15235326147)) (node (lf 12765570287955625000986) (lf 909828288926007304) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 210014103650366))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1035930175722176536) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028745) (lf 1035927977370370102) (lf 7047028745) (lf 7047028745)) (node (lf 15504023779) (lf 999900282413105174) (lf 15504023779) (lf 15504023779))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 7822239228152575868956) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 1117002666804641864) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642313) (lf 8781695102167609573408) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1745053) (lf 14227767307) (lf 1745053) (lf 1745053)) (node (lf 11584834533905444192282) (lf 11543642156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1761367) (lf 9150621013826612281444) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 1044957171689521246) (lf 2023635) (lf 2023635))) (node (node (lf 4228112411) (lf 1117004867103031372) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 8043618180232095678508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321755) (lf 8191291192222633558024) (lf 6510321755) (lf 6510321755)) (lf 3178761))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 1035940071326973976) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 8486457139288823463994) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307497681061) (lf 7453205266386399789082) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433739) (lf 3473789) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 7896107269240841109532) (lf 3959873587) (lf 3959873587)) (node (lf 16040714439) (lf 8412724216084984234060) (lf 16040714439) (lf 16040714439)) (node (lf 16040878251) (lf 828759099599880230) (lf 16040878251) (lf 16040878251))) (node (node (lf 7896026205551422750854) (lf 15436177510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 112163608428616) (lf 4228309039) (lf 4228309039)) (node (lf 1108007568553853078) (lf 6272568599774962565128) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974903)) (node (node (lf 1318945) (lf 1117015860944044039) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 9150539918246993887276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304989) (lf 7453223273088327909388) (lf 15101304989) (lf 15101304989)) (lf 3293455))) (node (node (node (lf 9740205143287027277830) (lf 3490133) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538393350181) (lf 1117012562409111576) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 1116994970223247418) (lf 51132458688581) (lf 51132458688581)) (node (lf 108203214782563847118798886) (lf 882806692369694746) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957257) (lf 109960223064088) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 8043735265026314502172) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 981901274516242516) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941677) (lf 7453277332776530870314) (lf 1941677) (lf 1941677))) (node (node (lf 120409073885339) (lf 963864887586111532) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416589985) (lf 119860995244116) (lf 12416589985) (lf 12416589985)) (node (lf 5704851481) (lf 7453205256490795139080) (lf 5704851481) (lf 5704851481)) (lf 1153058410315186360)) (node (node (lf 2617548835) (lf 13422362648) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 7822257256844736544822) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025195679) (lf 7231979437793722482700) (lf 123710025195679) (lf 123710025195679)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 954863182198259736) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 954863184077553718) (lf 7047028807) (lf 7047028807)) (node (lf 123709890896033) (lf 8191075027137100775446) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 80999653353768227677749252) (lf 3457381) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 10469900316) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 8412697192288196706376) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266164902) (lf 8560081971703559094304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1466515) (lf 1026906486276390940) (lf 1466515) (lf 1466515)) (node (lf 9076653869361651826838) (lf 9150611967044938924060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916691) (lf 1117010363386036310) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 909834889216999492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10537361549) (lf 1008908577555300363) (lf 10537361549) (lf 10537361549)) (node (lf 14161633475) (lf 136354475212896) (lf 14161633475) (lf 14161633475)) (node (lf 122610379350219) (lf 7453340364479616499720) (lf 122610379350219) (lf 122610379350219)) (lf 2105569))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 954873077803057176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 8412616119798322495546) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892579) (lf 7305793441184017317910) (lf 1892579) (lf 1892579))) (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 819740901605031964) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 136904835899593) (lf 8560054952304818077732) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47830836387863) (lf 14362435670) (lf 47830836387863) (lf 47830836387863)) (node (lf 102816351084699) (lf 126456051843126) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232641372183) (lf 765696606900404250) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7453376422963449479230) (lf 1728691) (lf 1728691))) (node (node (lf 6375858207) (lf 1026937272601968724) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 9150422824656682041388) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321749) (lf 7453160222693544607756) (lf 6510321749) (lf 6510321749)) (lf 3293449))) (node (node (node (lf 188423) (lf 3391821) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 981901273039798296) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175256455500754599946) (lf 8265105217603160948794) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108474179749) (lf 6493992588950267789338) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 8486403079600620503068) (lf 1466515) (lf 1466515)) (node (lf 53331750412365) (lf 8486529206778466173004) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723052202) (lf 891813892429758502) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214797321) (lf 16644104312) (lf 2214797321) (lf 2214797321)) (node (lf 12819325087) (lf 125357748158536) (lf 12819325087) (lf 12819325087)) (node (lf 8120885333) (lf 7305586267904576503816) (lf 8120885333) (lf 8120885333)) (lf 16712130791)) (node (node (lf 87046200935750735069642768) (lf 126453166243942) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172895966150788) (lf 9150548925446248644652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 3227927))) (node (node (node (lf 900799099506311300) (lf 3342681) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307651620) (lf 1117015860944044056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 8486421118188385828936) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608643239) (lf 1044936278955327514) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9731940489) (lf 119856096296984) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 954848890426392604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 1008922872280514644) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 1044936280029069354) (lf 1957999) (lf 1957999))) (node (node (lf 8043492070650799079562) (lf 1008900883859898412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 104465954111648) (lf 14227996756) (lf 104465954111648) (lf 104465954111648)) (node (lf 8120967193) (lf 7453223270889304653832) (lf 8120967193) (lf 8120967193)) (lf 893021)) (node (node (lf 11208532131) (lf 14630469656) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 8265145767599913156766) (lf 7453376395475658784780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 16643981336) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 9150485880549023481910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843297) (lf 8560226075896518934540) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 3162463) (lf 106507) (lf 106507)) (node (lf 130304007577771) (lf 94568469331996) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 8265096218100487585864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608413863) (lf 8560181047596826542106) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456905) (lf 9060614168) (lf 11879456905) (lf 11879456905)) (node (lf 135802505339063) (lf 8265123215508996046876) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008921229322190992) (lf 1035944470044786772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584210991) (lf 7674755355251759988778) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143888236557) (lf 1116987274916986924) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 126458199326806) (lf 1597507) (lf 1597507)) (node (lf 12691900407449786056728) (lf 6494019600652427411464) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 2105565))) (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 900822184887795736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 9150566945342316298294) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005126304) (lf 7453232285785140805654) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112710479126669) (lf 3457383) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 8043555121041219354652) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 1008916275210747976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731273498697) (lf 8560172043696106668064) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013756563) (lf 12214951990) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 109962706092076) (lf 1531963) (lf 1531963)) (node (lf 14698569875) (lf 1026940569324912730) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 936857586492899398) (lf 974947) (lf 974947))) (node (node (lf 990879889489084556) (lf 1008916277022687304) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042021443) (lf 136354877866086) (lf 55531042021443) (lf 55531042021443)) (node (lf 120410684874907) (lf 7453376393276635529224) (lf 120410684874907) (lf 120410684874907)) (lf 3293443))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 32438613270563) (lf 1035937872303685656) (lf 32438613270563) (lf 32438613270563)) (node (lf 128106595131529) (lf 8265060181606887161914) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876069) (lf 7674737329858134196246) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 7896044218846057807900) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448519) (lf 963882477960216652) (lf 14027448519) (lf 14027448519)) (node (lf 136355080093896) (lf 7453340379872779288612) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 117660227125306) (lf 4094124077) (lf 4094124077)) (node (lf 122609976533143) (lf 909835984232333382) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 7674737355146901635140) (lf 2023543) (lf 2023543))) (node (node (lf 10671579287) (lf 117655261069323) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 8412634126500250615852) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241755165) (lf 6272586616372495335436) (lf 6241755165) (lf 6241755165)) (lf 3260685))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 981902372551442456) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 9150566947541339553850) (lf 13893198019) (lf 13893198019)) (node (lf 1062975421309026468) (lf 6494019610548032061466) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 85771235328024) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 8043699236229295472668) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 1117004865827897420) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 1071957877524906022) (lf 7584194637) (lf 7584194637))) (node (node (lf 85232590831888008332066826) (lf 900814492802809900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 119860458373196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120885321) (lf 6493947543058389352456) (lf 8120885321) (lf 8120885321)) (lf 16577650871)) (node (node (lf 15100813471) (lf 954848888546885656) (lf 15100813471) (lf 15100813471)) (node (lf 47834057990211) (lf 9150593961442522431532) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510338127) (lf 8560081960708442816524) (lf 6510338127) (lf 6510338127)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3326247) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 981879282806915096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8412634131997808754742) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332689952801) (lf 7305604289999667413014) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3342687) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 112160655638556) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 9150539933640156676168) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805726941383) (lf 8560226083593100328986) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14027202705) (lf 774704906874748956) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 981902374027870294) (lf 5839167571) (lf 5839167571)) (node (lf 16040911055) (lf 7453367408067613327408) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129505521677) (lf 981884783653765174) (lf 51129505521677) (lf 51129505521677)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 52232909905947) (lf 7453277314084833198088) (lf 52232909905947) (lf 52232909905947)) (lf 210014640652382))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 981886979388424216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094345) (lf 8486529194683838267446) (lf 7047094345) (lf 7047094345)) (node (lf 6913040483) (lf 7453277321781414592534) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 6863008536317934354460) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 66528037642341) (lf 8191264183819008819232) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1745043) (lf 13690830859) (lf 1745043) (lf 1745043)) (node (lf 11584834534455804051498) (lf 123156845821996) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14295916741) (lf 9150612004428334268512) (lf 14295916741) (lf 14295916741)) (node (lf 679987) (lf 936859785516154954) (lf 679987) (lf 679987))) (node (node (lf 4228128799) (lf 1026932874287022156) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 819749697698054188) (lf 55531042086981) (lf 55531042086981)) (node (lf 990912328639266970) (lf 7674755336560062316552) (lf 990912328639266970) (lf 990912328639266970)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 10994520700901422022666) (lf 963882476215304216) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560226109437932765320) (lf 7896161328929044070458) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 107598678058756990325784612) (lf 8781559988681230073878) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1433745) (lf 3391869) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 9150422815860589019164) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 8486484170782192386124) (lf 14966972619) (lf 14966972619)) (node (lf 16040960171) (lf 7674755351953225105444) (lf 16040960171) (lf 16040960171))) (node (node (lf 963857191810515078) (lf 15301959780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576148511) (lf 126456320278586) (lf 34638576148511) (lf 34638576148511)) (node (lf 999917328870719638) (lf 5682272789415183171592) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 8191291226307494019142) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 119854284357643) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 7453205258689818394636) (lf 14832853149) (lf 14832853149)) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 117655261069336) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 9150593969139103825978) (lf 1679437) (lf 1679437)) (node (lf 57731273252903) (lf 8560054946807259938842) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 94567328481304) (lf 5435957261) (lf 5435957261)) (node (lf 1515685) (lf 918820093407363100) (lf 1515685) (lf 1515685)) (node (lf 101553901350691461298454544) (lf 8265123246295321624660) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315497005) (lf 7674737338654227218470) (lf 7315497005) (lf 7315497005))) (node (node (lf 120407194837147) (lf 954857688331354156) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819243169) (lf 13691125836) (lf 12819243169) (lf 12819243169)) (node (lf 8120967253) (lf 8559982879317617229832) (lf 8120967253) (lf 8120967253)) (lf 136905775456441)) (node (node (lf 15100813457) (lf 1116978477548142616) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1035922479812231212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 105784551419033653416149022) (lf 936849886958714892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375389)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 94565516541976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436416071) (lf 8043735279319965663286) (lf 5436416071) (lf 5436416071)) (node (lf 141302345490641) (lf 7305631311597431685142) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 123155772080156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 963880278936961096) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266394278) (lf 7674593220167616217120) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5570256915) (lf 954848892238331932) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 9150593952646429409308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150867) (lf 1008923971792142422) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 909831590682116158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164998020239958028) (lf 1116992772206690358) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 13624729795) (lf 125359358771296) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955624935450) (lf 936849886690279432) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 1720439936224313406))) (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 102262098051096) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912455614661) (lf 7822320309438543102010) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876195) (lf 1044936278686892054) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 8043600157037493141532) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 7896161338824648720460) (lf 7449747535) (lf 7449747535)) (node (lf 136904835916005) (lf 828753601907441700) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1745029) (lf 14228217940) (lf 1745029) (lf 1745029)) (node (lf 105015911276715) (lf 136350985551916) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376054855) (lf 1117018059967430756) (lf 6376054855) (lf 6376054855)) (node (lf 2023603) (lf 1071978769453793374) (lf 2023603) (lf 2023603))) (node (node (lf 6375596059) (lf 963886877818667092) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 8264979109117012951084) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241869909) (lf 8560226073697495678984) (lf 6241869909) (lf 6241869909)) (lf 3211529))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 112157702848536) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 954865383100809274) (lf 1663051) (lf 1663051)) (node (lf 125909316706469) (lf 8191075029336124031002) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 3506557) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 8043681221830785957916) (lf 1499315) (lf 1499315)) (node (lf 16040845519) (lf 8486511192379956658252) (lf 16040845519) (lf 16040845519)) (node (lf 16040681643) (lf 7453277330577507614758) (lf 16040681643) (lf 16040681643))) (node (node (lf 18143619768329) (lf 1106032) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 116561655005256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076798001593970114710) (lf 6493929528659879837704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986798679)) (node (node (lf 18144022470681) (lf 1117015862219309152) (lf 18144022470681) (lf 18144022470681)) (node (lf 7822338331541218279556) (lf 8043744281021662281772) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 8560027917512914272268) (lf 14832804045) (lf 14832804045)) (lf 3326223))) (node (node (node (lf 110510650499205) (lf 3178841) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 1026943867054456856) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 7822338331533634011208) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118569510) (lf 909828290133966874) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3288604689) (lf 109960491499544) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680279) (lf 8265096193911231774748) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709085573321) (lf 9150566961834990714964) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676941) (lf 8560081977201117233194) (lf 15906676941) (lf 15906676941))) (node (node (lf 120409073901723) (lf 981879282806915083) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248493745) (lf 123159530176596) (lf 17248493745) (lf 17248493745)) (node (lf 8120868889) (lf 8560009900915381501960) (lf 8120868889) (lf 8120868889)) (lf 140754200477880)) (node (node (lf 2885984291) (lf 13690830872) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8264979114614571089974) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025162959) (lf 7453340366678639755276) (lf 123710025162959) (lf 123710025162959)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 963870381587218456) (lf 15369281699) (lf 15369281699)) (node (lf 4899528713) (lf 9150539923744552026166) (lf 4899528713) (lf 4899528713)) (node (lf 141302345375905) (lf 8560009908611962896406) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81000833945388945089052676) (lf 3506533) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 136349911810076) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 981894677446475848) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870067985174806694) (lf 909828290536620064) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1728659) (lf 85769423388683) (lf 1728659) (lf 1728659)) (node (lf 1515703) (lf 1035913683719208988) (lf 1515703) (lf 1515703)) (node (lf 14698602707) (lf 8412724223781565628506) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992464) (lf 936856486981271620) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14832345243) (lf 102262098051083) (lf 14832345243) (lf 14832345243)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 122610379350171) (lf 7305793433487435923464) (lf 122610379350171) (lf 122610379350171)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 963880277192015896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 900822187572265018) (lf 114912455614601) (lf 114912455614601)) (node (lf 15504007363) (lf 7453367393773962166294) (lf 15504007363) (lf 15504007363))) (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 9150404801462079504412) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425608) (lf 7010555471708161441828) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 47832447000599) (lf 14630469639) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155454634) (lf 12214730806) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976631495) (lf 999883787524096026) (lf 122609976631495) (lf 122609976631495)) (node (lf 135255098540210) (lf 7674755366246876266558) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805829787) (lf 116555749425163) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 7822320301741961707564) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321741) (lf 7674521151578461880332) (lf 6510321741) (lf 6510321741)) (lf 3326217))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1008922871206674456) (lf 11745452195) (lf 11745452195)) (node (lf 120410416455883) (lf 9150548933142830039098) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307497435301) (lf 7453223280784909303834) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 3408255) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 900805694897848348) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 1026932872743518284) (lf 62127843434573) (lf 62127843434573)) (node (lf 129757540335786) (lf 909828290939273254) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1269787) (lf 16643981323) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 126457259802696) (lf 12819292335) (lf 12819292335)) (node (lf 5839167513) (lf 7453160220494521352200) (lf 5839167513) (lf 5839167513)) (lf 16712130775)) (node (node (lf 10625756950164884652048) (lf 1117019160754192486) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167501956) (lf 8265123224305089069100) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690034775) (lf 7453250294686092181516) (lf 53332690034775) (lf 53332690034775)) (lf 3277079))) (node (node (node (lf 109960357789828) (lf 3359067) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421238057828838834188) (lf 1035953265466703896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 918844282663174216) (lf 51132458639373) (lf 51132458639373)) (node (lf 135805726957799) (lf 7453340374375221149722) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10805715085) (lf 123154362794008) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 9150539909450900865052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085524113) (lf 9150593983432754987092) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211047) (lf 1071957877793341482) (lf 7584211047) (lf 7584211047))) (node (node (lf 8043618172539944263818) (lf 1026915279751708683) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140750240546992) (lf 136353669906516) (lf 140750240546992) (lf 140750240546992)) (node (lf 8120770585) (lf 8560027915313891016712) (lf 8120770585) (lf 8120770585)) (lf 892989)) (node (node (lf 11476967587) (lf 15033171992) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 8043681236124437119030) (lf 118211393151171) (lf 118211393151171)) (node (lf 1008928926708973726) (lf 8560181039900245147660) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3326241))))))
set_option maxRecDepth 524288 in
private def p33501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ac0f050df81a2038c16950dd91be1e3a86dc2f920414366128801102c9435e01c80a0a1ab41a440a50d18962016c1c690d0a1a7016c868c41b07dd433686680c6a19f218c27550cd8fa241a403847d78fae031a865c05b02ae050a864c0cd218f037c16950bd819a034c85e50a58c1e4292862d06910cd430e1368f74a1831f340635013a02608ba85ac05b216942fe1968356904741a441150bd893202d285dc0f12173016c03a50b78a6a181c2fd50b5807601b2859c15701e20a8481050b18c1e13ba810c05b208e2234406822d0022001c810504780b61ef43f09046907722ac41d50af85160b4a3f4c1150366022c19682f902ca427481e87e8a15b223440c484591762112855c119202d214e41e8852a15322343f65037a06e031a853c7cf018d3e460638f9109d1429606384ef1f233e443e650a3a0d6076a850c05b01d20274037909fa0d21f1284ec115028109260458248a10f1d04843483191a220c284dd03d0ff542664558816a12f018c800c0472001420e0319082a12b21ac41e87caa1270274848c819111a1f22847c08f02020a2c82d47a98f5221aa846c2b10479422e3b68783117e23444675089819a036482050878e921db2440c8d11101230646188c0a10b1f54063486f91a221ba841c10720813f664088fd9058d42060fc9057a0ae404283fc1ed070541f63a985e50f2541ee0e48366a0f31a947b85077a06a0e1283ac2d506a20cc281ac0ff206941ce26580e4a0e3135c300485181fa2142805c0cd01a6402a80bc065039a405a813c0c7204e204a837c8c9102141b645d8808a0d71fec834c8bb0f71419e30381de80f303f403c506580ba031c81d8146905f2374417506381c20d9a821c81320860b2203dc04700f51f0e46587c29eeb1cc43c18f75116d418646d8792a0bf1d0444888db8f063dd446d505d9eba225a82dc04f01654166045805f03f2412482bc24b20ab201c829c8cb1025414602f9048a06f1f3446487c090a3023c02280b28f57214c3d4c0c70f561f5a3d0c805101a1e843d487b510a240da827c7d1018d40de81b8070a09b22ec426504b899e1812824c1f9045d411e036800502813e760248f9ca08b027416387c32087232c4105041808e01e281fc095098a039281cd039018d40f645d87dca0771f7445d87d0a0731f4c7e38140904b1ea4412503780120fba81ac08f0342402a819c8c90fb140c602e803b01e2055c806c06d018e40343da502f91561faa816c8490fed407680e8804a0572324402502991961f9a424c8c91091409e46587cea04b1fdc0ee417f812205fa811c11902991f7e3ef88ab101540860a0806d203f1f6480ec8c90f69406e3d4880ca033011403c5017860a053280ac10105a5404e40680c70f521f520c1c091030540460fc822c830704840c1500f858e031c40f900d91921f32805c04d01652cce59a86a9166540260669007819e0d9a802c067057a07f411e48b380c601fa3d7c7af1165400e0258f82a003041403c4fff8122060a7fec4d30c093d7e3a48f5e905b0f0c3d8c5d70a6508263d8882c840f081c104873e9fdf176c7f74ffb8d761dca7fcc16303211ece45e87b311b622463a487928c271e0c3098891119d3fde3b0879b06461dda7facfbb00693fce3aa8792904f2374413489191a2224245cc13f05fd21fe45c873090e3230c43847ef90fe23743f74833910a22544194ff190da20ae46e887e8f5b1eb441582fe9fdf07a405381a69fdb0ae41324feb8bae1bdc1e784a29fd31bcc2e684650945142e3c7871f11b6237445645018a0203442854fe78cc21e242994fe5803a00c41eb4fe3840207fc1a24fe180c6041c03c4fdf8f0e17440f881c306fd3e361cb8f8c99cb3f7c35186af19c93f7e67386a519c53f763cc877a9fb73f3c6db841d1b513f66464881e9faf033406886009fab3edc3bc4fd389a6073c2a385fc9fa3034407081f09f9f10bc20b8dac9f9b01a42028763080501ee031810500f53f2e0048005000212cc20b853b07da050c7e4c84f1f8f22ac3ef4fc5880a19ec342873e9f870b641784fc181ae037401a4fbf8e8619447dec7831136230c4694fbb8402080c39f454f8ec6153c03484cd08093ee603484cd08053ede3af85fa9f6b135c0724fb3823e14a27d8c5d309513ebe39987390aa13eb62648fab838a17f27d4c79b0ef53e9e3ae87789f4b178c3094fa3820a3e860318078910f23244434f9f823204e27cec063089201f27cdc6fb0f153e6630c8f97899214227cac6c90d861d7439f4f9380c6111c03e4f919192218a7c7c2b50e253e3604a84cd08d915562aa87350a9d3e2e30f861d0f15185e30b86150f153e262648509019a18027c3c5510a9e1d8c2ff4f81812a0e447c045ff898e01a421b838f080917ee2ff80e10bf53e160e28619099218027c1c0630212111403d4f81891213142364f7f898e10fc2014f7d8a42148c39e82f11ef7089410f80349ef3176c3c54f778f0621fc7bac8dd11993dce10282649ee31d043b6864d1edf22fc44cc8d111313db63c1881d116a23527b5c6fb1ed3174c3c54f678e7a1cd40e381c906313d962da85949ec713dc27f80e49ec31d043a4869b0d3e1a8437e8f5f8eda1e4445e8f5d91ba236a7adc12902f93d6639c87350d361a5415f823c9eaf146c28e80349eab16d42ef85150b25) (ReplayFast.packedGroup 6 0xcb488f81648b1f022c3fe87f91156232c40b87e721b101e6022806500f10fa6849824c85f71e747b5416b82d60bec7748f0d1cfe3c0471d805f054202240d981f907d23a9407b91051bee09ac0c3824b10262064465888d0f9e1f24063809d006e010403fcf3b00c601fc7c1843b1e7e12cc79e43e983f204540d980890542017c7d18df701da09ac125881311961f3c06383e922063b1a1f4c2a1011207e4135824b1026232c41088151176200c3d280ed00be00fc82c82c9002e08541f486a31e7a3d0c220807a85f70bec7398ed71dea38bc1f1c089036a0cb415581f905f2094440988cb106e42fa17dc2a3220a0bec1f18e6d1c56377c04481b5022a0be4076858f1d76440c74c818702b206d4166909b03b5163e076805f00c607d413b803f045a2034402888d11921f543d387c90fc2207c06380170142051c164838707ce137c29a8f051efe3c1a1f1c2a3011607e41f18e111b7a06d419680ed04d6094440a88191176223440187c90fda163c70c8187013a00140b2458f84d607e48818e23007e084a1f1c2f903f2022c02f82a307c63734135905687c70be40fc808b00be0a8c196912885f70a8c0318ed31cca389c6ed808b036a0cb408a826b049a206444687ed02ca061c8008e9485ef1bec25142cd836a017c17c909c859718647d6416b859605ac7748f0d1cfe3c046ce8e3b059a3c5a136c115036603cc04487b50f72232445d87d90fca20443fd90cb02ca092c0ee832b04da3d542da8f76859b06cc07981f901120a8402f82cd1d4a055c17b9059049619ac40a88131176232c3dc87cf104201b403a80c7059200f41f2911885ef09a40fd42cd82b603cc0fc8089054242a4125881511761ee485a81fb85de3b1a0c4c089224d05ae16582cd1dae3b4c6c28e651c4e0a8c045832d00b603cc0da81150e0a38cc17d82f70fd605ac0b2858b0b76411c74a8157031207ec77983e3102a204c45d88cb0fba1fe486590b703c10f8e04582a31c9d07ee08a808b1a8a163c1f18251049a07ec8615047830a162c079805b01160a8c07f9011102a204c45d88cb0fba1f3c82380c71de612bc0e2815b21e6050a823c81311961f3c89850118116023c128824d03ee099c82d8eb887c7205440988bb11961f743e783e302851fae196808b05461fac45588171c9f09440fb8e4d85de3ae2382c15b036a03cc02d832d054642743ec88c90f6a016c0459047111a20648768250874b17ac2f69064859b0b2c047805f05560e9471982f91c2238bc6af8e2b011206d4079832d03f2094440a8813103222ec465888d100620243e787f910421fb411780c70cd612bc808858b2102393488b8e19059a0b1c382826704d2393c7118713009e033c06f80b30c020614833511781e60aac16390a984ce40d2840c0f322494046044816b000a0bbc711826904250e96155805f074a35b47398e6d1c22022c0fc81b92166404472a88091176205481a826704950e96155805f011244ac0da82ab22363bd2165c3a52152162c84091171dae3b4c6c28e651bb60a8c045832d00b603cc0da803904d609344098819119622343e788210f92031c86b809d030e3a548988ef305460b2c26f8f851de144c6079805b054644962f680c6a22f0be488b8e10a1030e9484083a5011206d48928ed71da636147138ddb05460cb402d826b049a205445d87dd02b64272892c1b50112017c15591251b1e3bd47178de5065a07e408a80e90072094440a88131176232c3d287dd10121f3c00b81470466031c897c38707d214d433584af225b3c44205c06908154496155805f01124494895c32d03f244a61288815117620248085125855606d488dd1251c5517a60fa827704250f8e2f480c6874b3ba47868e7f1e02367471d8df700be0a8404481f901e606cc08a803904d6092c82c88151026206433588bb119622343d287b90f9e20843e4801700e2031c16480a1074a0f8c88cc4e11e763cf42ff8f3ea153446c85490819cca39cc6e68e6d00be0aac043826b210142a688d8089036a44640da8089055642a477a8e2f065a07e408a912782d6447e84c8250a1530aac0da911f022a42a4892cd8b01e6056c81051238c02180c890c51f0b5d42a6155805f036a022419690a8a23f0aac02f80891c5636f4196901104d64154126511d8dea0a5a88dd11b1cca0be4708511b811206d488b91199dae3b4c7138ddb05460cb408a826b02d6093484cd0990fd5445e04482ab05f238bc6af8e2b1b7a03cc19681f904d63f6412848398556017c0da90bf10724042854d01102d642a44064839901222ec41c4e339dbe0be4719511591921f92889c08701da09dc01f809ca22302440e590faa21f042c15882d2a21b0704072510b83fa089a80cc1072031409e8138250a21303ec25a80c6a20f1f4c0634fa3808a3e8a882c04500c601e2881c0491f4544060c28164a1ff01247f050fd808a3f823f4c05f0fd143ee08784c901c940de81b80a08107012c04150f98e3213aa87bc351144d43d642487b48f57016c04687ab21a143ce29a8604a1e3031c42b87ce88bb0e3422e50ef8e823d7a876c00700d943ae1539010a077212c42bc8cb10ad213604982af01c91f46063903b02851f3606387cd0fa2232445d87b5109a01bc00483eca1d33e140d350e780ce0ac407250e5884e13a2871c07521c3)) (q (ReplayFast.packedGroup 6 0x23240d78e111e8206144104f418232402c176814f05de20de3b38316863b0bcc0fc82a11026201c82990a904950c5618a873706390d5e7328ee9036a3b4c154832d00ea0bcc1ab883720a609440fb8eb905de3b7a1d2c1bd07493bce02d8ef29e2b0a7c3d347dd85521f72784c08720893b0604390369a8b017c80948dd80d23f123d5c4b90f551e8603087a091b306b4818454f8a9e1542382c2a90e09235e07a90e491ab12d4858445d811a1172469c087214123463508fda919b17647ef48cb835a432a464c1ad2165230e25990d29177021c86b48b5854e4162455c4311f9d01c602d807080db016c036407380b601ca037c05b00dd193e3a1864e82cb02240b2422d80be08b2050c0870141093e045824e8497022c12541678112059a1f7c06107dd0276043809c88b7023422d43ed80c20fb21f8c06107e105a604481688463017c118423380be08ca117c05f045d051e02e8146828701740a1414580ba05120a0c05d028111660468458813f021c04f40a3810e028a296c7450a59094604582508edb1d043b6424d81160932328c7430ca1192e3a1864a8c9b1d0c32648a980ca410243fc8c310fd229646188a49137230c44d48a791a2233242ec8d110b9206e468881a8fe323443f84879917621e2401c8bb1005225646490c08f3f23243cf4855919222a241fc8c910a920d641f88348feb20fc3fa4893912a224a442c895110921d644a887490c3225443047f3912a1fca450c8b5114d217e45a885e913b22d444e473191ba1cc2447c8dd114120f641e888e90fb20f443e486b907a21aa423c83d108d222e455888a90f722ac43d47fd91561ff200bc8cb002d210e46588429003232c400478391b21e0a467c8d70f0523364678782916f23343c1488d91aa1e0a3d1c8d30f051cc645b8730802f1e8c00b479f8f3e005a3ecc0f100b61f6240cc32d036a0aa41ab481380be43aa408c06721191fb63af87768fcb024c7f647e180d23dfa3e7c10d1f3111b604a846c8177023c05d40b7811e02da11ec067047909060338240847f019c11f424380ce090a132c09304c910260498f72880b01a4202414d80ca05320a9c06502a5055603281548103018c04040b5811e02d2059c08f016502e604780b882a301940a8414f80ca053a03ec06300f9101e0488f5a82fb02440be417b812205ea0c0c0910301100e034840687d301a4204416b80d2100a063c3971f7101fe0848f9c80f30b04839407582d601d47748f0d1cfe3c0402f82a1011207e47c18ea5035603dc03c8df704d6061c12588131032232c44687cf0f92031c04e80370072010403f8d9c80f33c347c18ea51cfe06ac780808900f2367408c80f700ca05340e78f4107d21ee61348ec705de3c5a1f4c1f90542017c1259059102a204c33588bb11961ee43e780c7221212fc79f8f3d0bfe400479d407582d6204403a83e91ce6363c76b8ef51bca0aac0fc80e902323c2c6a28e9b030e1f7413784db85de3b021f4c2a31f060fa47328dcd1cda3954043826b03f21f921f4c2a301120fa426d8d8b1bbe3a640798039030e411413b8ebb05de3bea3ecd0a300d9136e02f81b501120a8c032832d03f20464128814d102a204c40c80cd01c222ec465888d0f721f3c3e487e101e6031c3ec84db0e0a001403687ed1e11136e079805f01123c1c784803904d6061c03890d7081a11bc26d85051d593c260ae8dce9e0f017c85a806d00720bbc6ea47e1854635d43f08d4a8fdb09ac3ee43e981120a8c7698d851d2a376c19680f3030e00e413583e880eb20440b580751ce6363c76b8ef5011206d4196805b055607e412888131032232c44687cf0ff21fb478587e71d3603c4063811901e20224032814d039e201478a818502d21784781c15d03b91f9e03281c1029a00740898f5480eb20440b587e71cda3b4c6c58089036a017c7c180751d313bce308843121c52076321803480eb0464032814d02ba01d23e9c2ef1d7501d60e78f0901c2033407980750c1a078203ac0f305461fec3fe88bb11561ee43e9807500da4424206803d1e0e3c0c24c8504901322d440e47e7902205ac7d680650fce07e44048d6d1caa04640a68e77035e03cc04582a3100a061477988cb1026092c1348f5385de397a779c7f9104305740ed4805819a0134047900b016a0bbc402480983f2017c04582a300ca06d41968251102a204c40c88bb1196223440487cf10421fb408c814d02a2073c77980f3018e3d4c8245001807a10ac0384f538cd6038406f81b505460b1c384826720161c4c0c28f530bda05a2779c1cf019a046402681b50546023c6ba8db101ee44240638daf097e17b46d381690a86061409c80b5217a1ec23f3c08b054601946c28e651d2a03cc0da832d0232053406681cf1de6400446587e71026094480880112201400602d87cf0ff2031c2f3815d03c13f662c781da9eab03fc0478705030a3d527d6c16b1f0707047bbc06520453da607f808f1eab02d40598f4385f607c2727c79d1ed1351603281c1029920460b5880d80ca0464844814c900b1bec14a47eb8ebe1dca3f2c24b1026232c41087d48fc303b413581870fb91f663ec826b1bd91f76045832d04a2206444687c90e0a001404e47d585461f523ecc813119620841518e9f0fab03dc16347a79fb2092a3d2c26b04d23752382c08b036a) (ReplayFast.packedGroup 6 0x5e03a801701463b5c7398ef51bca0a9c1f58e9b030e03ac26d84df84de3dfa1f5cef51ce6379484b8d8f01d200e48558e2f0366056c782432b807203a47b940a3802e01d41ab87d5014639b46e681f904d6022c07b8f148147028c195815907d5120623c809e8657028c6ef8f9904ee1f4a051c1ab011203dc150805f03f21e94789800502b23c4413581870082092c821881720a642b4195902f214e1f240b380a30b7203dc13581f90542092c85687c901463dfc7ed84df0dce120442f888d05de3502789c1f90542351c0ac8f11a15636f2767c1091f411e9617782930f4a27c26a3c0f7030e09ac7b947d580ea010c1b58e9887d742ac715435786ae3b4a00bc075220a005c76b8e731dea363c3ea8e9b1d9e0fac6a38f129e1f131c0b54d479d9e03c40d580891e1e351c782c089022a3c12787c103054e07e402f8037007a3c3c24c80b704ce092c45a881520a619ac83490a70bfe42e41f28f109e0b0a9c0fc805f00da1ed4819902b112a1e7c0a1912f20a13b3e0ab8d4687d703c40d583eb1a8f42ac71748d98c220772464c68108151c06174873e87d7045404483eb0076136a1f5c2a703f2017c03687b5206640ac44a879f0286414425784b3070e14d4335912c848f131c2814017a20a01d41238ed31cda362c150808901e642ac71581b3022a1f5474c87d302ae017c0fa90b5007623643da87b7002e12bc819902b070e050c117853507d619ac2058f0489c3040c0d2849b0169091e88280750086091c82d431d905e22da123c4e100860d5c03a870102ba42ac02681ab02060c744648267016602dc0c2849920b20c740d580f703f2017c14f808b022a3b3c01e806d0f6a091c819902b112a1e7c4659051095e0e1c1c485350cd6102c6a34ecf85de3b22464c0f7020607e402f829f0116092c45a881520a619ac834903d214e01b485c84af000a00f420683e50a0a126471f8f451e82232a270d10500ea010c82d8ecf00860d5c03a87010356039c0fc805f2156138418e88c89bab0e3c1eb48c9a156033406782ef1c4623241798dd4a0e700cc1ec50679f76089a767d10500ea010c767905b9ada42ac7088157063a3d4a767c04306ae01d4380804d035603dc0fc805f21563b3c270c1571c96138482cc2ef1c45138614f808b04d200ec1258fdb102a414c83490a709c201c2767c1f900be0bbc18e81ab01ee35047678e232092099c0598185048e10c485c5049853e022c1258fdb102a414c83490a709c242e2823c60d0a72077484d8142a04b22548124807912a433a380c35700ea1c0406780cd01fa07e414f8dd505e6204c4039053208d37563d383668e0301d41ab80431baa03dc0d581f900be0a7c0459049206212bc0fc8269116a3f6c33587011b66415e1608712a09342148569047849609a48184dd5809a3e82401c38f08151e9e16c83448087200c021835700ea07e43d38dd51bda42ac0ad8dbc9bab07e43d3831d1baa0bbc6f64e918a8e102a3d3c0f3053e022c13587a69007200c74f880300ea010c74890ab208b056c70c4e919006010c74f831d1d21410e0b2909904a141068348070a06f13547efc38f08092016079843110090c76079829f04d23eb2021c35703f2022c7ef80431b9e09ac0768f14808740dc07d80ed1a9638048018df903f20a7c88187a51baa092c021831ca06f07e404590971a9609ac78a503185de35f2811c0491f41406e1c483ee9fbf200c7ef5013898e102a808c49d016d400637a82949fdb07347bb4fdfa20a35d27edc29f2086092a7e7c6e5114d3f1643184e89f3b1bcc3c54e27905617842c9435786ae3a5403a8f9d1b0a389c76f4e4da0d242e2713d0ab1c9a389a7dcc38f07b139367dc82691c9909b61c783da848f04540ab81ab053e1ed488a816702ca091c1364fb9853e03dc0ab8e4d1f5b07dc01d824b21aa01b27cec357220a3b7c74a8ddb04d601d48558e2702b23e6688e89f09eff00fc0fb8f73813a4244125435790060d5c76f4f69821a07c21abcddb1c9a09ac14f803f06ad3d561ca83930e7d0a460278291094202da786c1b71129201638c84b709d5200e03a87d5838620121abc1f704960c7640a8803042501d603a8357063a39cc77a8f0d03f20aa419687b985e61f522f4c0471f410c7618e83570bd21ee477d8ddf1d3239b40c387d305423c26076803f04ee3c22748c2ef1d2117a603a83570f720c746ef82f31eaa362c2f48efa9eb70434281480b906e053a2f4c80b0fa600e440388010bd1202e15082f3101608b27aacf5522063aea7aac0ed054207d413b822d2056207c1634f418a6a0fa23dcc35703f20a8418e807505e61ee46e6826b1043092c40a906d10251ee60fc82a10f720944125832d04d637da18ec35700ea0bcc18e8f0d1ce620e477a47d584a21ee640a906d04590c76882835700ea0c747368f011b1606d43dc8e9902ba1f52405c1f50fa51f5617988c91c563c0407982a1101608b400381f50fb201b475d81850f7a3d0441282670fa9202e17988c91c563c04079880b203640ac3fe87bd103e076c85a87d5030a3aec1338f408f731ee40e08805809a06847b447b9862a01340d088051ed10c761ab82a1220a01d417981f9063a2084409880720a61ee4125482183f20a841798813100e202c82987fd04a2092c196826704d235b472a8e5f01e6))) (q (q (ReplayFast.packedGroup 6 0x2e600881a5054e07e400b81fb1cfe02e414583e50f6a41bc1a9825087cb37341a7c03900d90a2e00881fb002e069405c8dcd054e07e41f2824b04de397c1778e76817339fc05c81af1caa0a2c3da90b51cbe0684847428b854e07e4815906f10260d3c12840b99cfe05a472a8e77054e436c70880b9214642d47a940b982020a9c045805f030a423c72f8fad216a099c3da80b9016640ac44a802120a219ac1bb828b1d12127424d878a851712bc25984b51d0a3a4474541fb8022069400b828b0202042c1f38df703f63a9269dc039084e11e4428c06f1043427c04f41fb9e2e0a9c0c384df03f50f9e77482a703f20cb41f28250874f073c0a6428b8022069400b83e7074e06d4774828b1bee00e403687b520561f763ee8812851706d477482a7051640d21f2c2a70116017c40a905320d241b4853806d21724144257803d007210341f2866b1bf23f7c6fe43a7802e069400883a707cd1fa637986de874f1fa41d388211bee136c7524821854e07e41968251102a41a403680391e0e37b21d3c2a7074e3a94026828b016e02cc0c287d9007a3cec24c8ef31e7d0e9e15381f90116017c19683a704a2061440a9053211e41a483690a7216a01b485c9051095e00f420683e50cd63b247ef8eca8fd30dd478b88390fbb0bcc7c143e7854e07e41f38e3b065a0e9c1288185102a41a485a806d1c4600e43ee43e7854e214481082f91e2e04540fd82a720420be40fc808b00be00ec85a87b5206640ac44a879f0286414425783870a6a0f9c335840b1e791f768478dbc8517099c1458fad1d8d004600b870500211f561b48e768e0b1f5408387048fab17a4382c3691b29178600d8fa08b1f18dc3304117835606cc70c4011834a0a9c0fc808b00be005c08b81070202042c0878d6d1b3a35d46a58ee91b5e0cb40c3858f2086094400881dd000a414c3e090a709ba027a08bc1a5002e045c73f8d6d0bc222a470845e185f243f46e685e1054e07e413788208bc343fc72f416986ea39da08bc1a5054e07e4045805f002e17843ea8ee91c0a1fa469d8d9d1aea0cb438287dd0022163c1288005022e09c413987c103ba205c829809f0b7e40bc85388b71c4e05a23f4c2a709be1fa487f8ec68fd30a9c26f87e9115243fc7114e05854e07e40c38d751d4a0cb41288815207a0b344548e1891e70ad416947d5854e07e484b8eb88bc3069415381f90116017c00b87d51c0a3ba44798d9d1a9635d419687e9011e163c1288d5f03ba205c82980650c0e40bc8538169095e162c2f08db1039e3f4c0728da7056a13046d948f3834a3c144794e05834a0a9c0fc80171c0a3ae66ce8215865a094410a88169c0b1f540d28fa311e737dc3f488a91b791f5600b81a5054e07e4045805f0faa23cc7748e051b3a352c196808f1d720944147881520a640f485382cd095e357c0328eed81ca073c6d884c31da738bc6d94e05854e07e487e8ed31bed23ce3ea81a5054e07e4045805f11e636746a5832d036a023c128881520a640f485382cd095e357c6edc065221923ce0d282a703f2022c02f80631f4637dc19681b504a22054829903d214e0b342578dbd038203941a188f290a306d40d98e3a8fab06140d28017056a376c3ea8d4b1dda3ae23eacee9056a0a9c0fc808b00be1f544288df71c0a0cb4023825120a6429c2608dfd1de310fc03e47d5856a0a9c0fc805f10a21f547004851856a06144288eed851e1b72774c1b503563a92769c32d115209446de8815207a0b3275cc1851ccb01340594ddb802e0b3c1ba8ded10a236523eac08b1bee381419681b5096e409a0d2c017034a0da476f41a59e1636140d28ddb01d23b4c7328ee905520cb475c8eed0faa3a52776cf0b1b0a3b4c77482a9034a376c0748eb90072399400887b500de1f0404f84311de2103423781b500b6022400b8eed095e441c10ac83b04293bb608585049d7339940d28ddb002e061c7888e94842b0dd440c82f31f0638ca0d2c01702023c2c6c28e651da63c4c74a80f1042a0e9c7748f25007600f475c8eed211e0a440d2837186e21e2a7a0c4b711293c960d587d89e2b175c3c543a780221ed40368005000e1c12008c32d055244548378f150022094210ac0f10202016c0448185211e3ae402681f7007602cc05a806d04ce1ed43db8fad20de2004154824f042a3ba40b181610f3e0a3c1b8878b0bae173424f8b75074e3bb278ac32d036a0592789c0171e230dd476f4f0b9cca005c78290971d2a3b7c6ed80eb030e3b4c78583691dd13c2e15484df21fe3ae2782d0fd002d3bd61ae80e49daf0acc0e890fa9d3707441954e73827204741784e2f8e26379631e86de9a8f145c4164d418c2213a23eac1ab1fb100de1c483ec802f005c01b8f0a80f3073403280788f931f0c3fc4037802e00dc77d47a59eaa0f6a26dc039030e1f621abc4d720ad0cae1608fb4814718dc36f40438c7a1a6a01bc0171cee0d5c0fc82a1014609ac12590ad01da022c02f8017008606ac0c38d47210a0cac01b80411b2a3c748018f2f09663c9421d88b28147005c73b80171bda010c1ab8017220a36540ae81ab01ee028c02680f703f2017c26d8f2f0f4a02cc05b818509323c7401e87d88f4b07e404582671e29136e02680f72092099c059818507d710c430890b920d60772051c1031de63cba03ac4d302d5) (ReplayFast.packedGroup 6 0x7de0fb826f04913c1e31f8f058eca1cfa780c2d10df602a414b4efb853e07dc134824a9ddb038c068823f003e01f2774c1c7024205521efc4cd07bd3b4e19d87e49d970d6416f833e9d930acc1b34ec7870a3b5c3154ec58c5e193275dc675111e225a75cc79b0f153ac62e8878a9d5f17446be4ead8ba214ca754c51f0b553a9608d817a9d3f14cc74cc7390cc13a5628c882c9d2314642994e8d8206141a1efc39708090f561ea802107bd3a2e08180b69d131cec3334e8590ea233a73fc7990f1539b623281d28b3717ac2cd4e3b8b9a1d2431b84650b5238ec36c4e5f8ece0c6272ac79d0c4138ee37e85dd0f1d38ce2ee88909c570f3c3334e2784b60d12711c6af0ed9386631b86d89c231e740f683809c0b0d341a04e018b9a11942d44dfd8fe6233a6fcc3c91fcd37de31d80348b2f178c2cb4ddf908621926e7c4e70dce120a6e6c63b0c7200d26bac5190b5107ae2db8d7483cb07ac0f280e49b671b8c3c54db184b61b6a6d7c25b067d367612d8d8b85b20cfa6c2c08d010e139c2414d7d8f3a1e2a19ac2d506a20cd26bac5110b31352e15c833b20f522d604684bd112920ee04780ff01c920662e685ae902f014405a48138f86212a3eec3ef21ea01c23eac63d0db11f4e0768477008202823e4c03d082a0fbc3dcd0f500dd011602280b48e13071c090817a8c531bec25546238b46101a2f3c0d10c7a415a26fc6290f0e188a1f3c2b305a50f8e04e87c903b90b3609382d902f509460258f928427071c0a641d38a3e17242f885a882d3046c0df819902f501d61c7854700e902e6077804108f20282051c6f10145005e0bd817f025216a2008c017002202e48418d8b0426057474c40bd85a6038c28240b98022005c1f380bd01ce02e407880f501d205a47568dcf1d3e01343ea84e103f505a60b48375034a37b20b4ce011e5e05a40ad8e4a82d33a24153836b0f723cfa05cc0bd002e02e40b48d6d1caa018c07590191b9905a605c80bd07ce005c0b481d31b2a02f407385e883a7039c15381f9210635d40758d4b009a1f540e98d5f215604646ce832d04a2205c41d881905e6053406f80e1039e36c43c68ed283a7420c1f1881282d302e405e80170fa605a487e80f91b5d05a66ba90fd0fa502f600882cd02d202f40ae8e54817b05a41668011002e02f40ae88b48313074430140bd802e00441f382cd02d2137c0c480df01c2074c08c815d0179085608782d2817b3ba415381f900be3a94757832d017a12fc1288e9f1d52205c41d881905e605442a185b11d5e130c75883770686179c2f68e2f18c21e2431241898e123ba410a815d065a0a9c0fc808b1c32062475744df82d200441f382cd0fba073c26f481d8c8a207241cc031023a047c20587e78d121a3c39f47dd89be1c2608c814d05e620e40ae8ea489bf057482243a58b16181210acea502ae38ea0b4c01702d2005c1f382a703f20dbc1ba82151e2d0b361f38017074a0b346ba8d951ada204c3f382a70fba06ac0fc805f065a02f41f182511abe205483684df03f20a9c08c870900ca12bc087808f0faa3bb2384c0df056a05346d982f30e1208ca3f3cd951b5e1f9c409c3691b39137e6a5818709be40c23eec04d00a6352c3ee8d7c8fcf06ac0fc805f017a12d42598db11b4e0f8c6af8119039e151c0a747dd830e137a1d2c3e7054e07e400b90970fba35b20c4c11505f20e940c447dd86de3ae21f3c011059a3614789815d1d290a3e1cd83990e7d069681a804d051e0692166d083002d02f604582a9065a409a008c017002202f41668d8b01e2084c74c42cd817a004400b82cd1d3203ac87e8dde859b02f400b821386ea3bea05ec01101ce005c1f380f101ea03a405e8e551d12373402687d5034b13843f340bd80220f9c07480f1017a069400b82131b9e0b341b78df6859b07e41968251102a40f483682cd0fba36f2109c01107ce03c400b821306de22d2109c01107ce03c40d280bd002e204c1098ea4902707e481a826704962054836881305e63e0c1ba8e331e2d22d61b48e9e8fcf0dec3c547b983f20cb43dc87e68e0b131c20243e78022069400b83e71ada039c87e8dcd01de03ac7448e552206020472f843f089209bc7428e8d0cde22d21f3c0170e0a0f9a3ecc5170a651f5614790108fa71f4c07580f91c011f4e6e780ef1d590f9e008801701720f9c8418d4b01d635d21f3c01721fa3674109c32d068627ca05cc0b9002d07ee1bb878a8173425c1ba8d948023005c00880b906d23bea05cc0111df600440d280b9002e39b478081b50556436c71581fb1bbe084c17983e684273e0c26d8e9883f73c0473681b503f6084a1f3c7d303ea42d480e822c84270dd474c87d900761f4a0fdc101030a423c75d81f5007642d43db8801009a02cc1338212822f0b5c17840b98022005c8418d8a8023069400b801101721f540fd81ab03520acc15381f9022e0dbc6e7803900da1ed4815906f10260944179832706cd0cae269840a822f07ec1b78101011e06dc0d580c303520acc15381171d5e0194145832b1dae134c7588ead1d5219c420d87a120a10d4e21c840483f707ec1b7835287cb12d444a435386d237b426d8e9e83f70dbc15381fb0f6a07e4837824b04ce1eec3fe83691d3e040402680b3030a076a145c065039a03920fdc101056642d41b490af1d89)) (q (ReplayFast.packedGroup 6 0x23f604a80910a1a144440c89d091e3035c064850711e123e6331873b05e123c6486827311de275c4f089b513820254016801b0126139c05189db07ba0ebc78f48ef8f36243406a80d301920d9c169837e89b7136c6df84711b75136e23984771c810c760d584da84e7243404a88ef11e223e4139891313220c744c588fd131e074c2ae898c91fb262c2e28993068e1d040b187830fea23f44c489198136065247ec5d313010c763ce88b90ba2263c0b1808f0122372c04d8f9d131109ce848890d11de23c447c89b91172246418e82731d5e272a139c74101aa023c049802b012216ec0b182d5068e39a46e58e0b04e61e0c41a833105f208f4731431d91de23c4848890d11f226e448c82d5068e1d0404780910dc61e1447e85bb02c61e0c18e8dcb1c1620d413583311ce20d3417c8381221e398a47ec90d11de23c44dc88f9123222e447e88b9011e24942bf856b1346270c28b90c1105a432c6f4492581aa034c1b3491b85a60e1248cc8b91236249448c8eb112f21d3c1a38741012a024c37989150b72229c45f876d12ea25e41a387410b7222dc7ae874f0d5e1a944b249bb89f218aa4dcc8f111f239724dbcf5d0f21260604a80930146023c016801b0de638224bec64b0e5614b247cc135127a435c4dd48f191e225f447c4979812a024c4bc497d826a15f447349798dda25d6051891c92d7176c25448f98c0e15bc47c492581ae035404a80930f0a42da478c90d0ade25ac4c588b9131e058c0c2860701a60324048892511e125ae2b785c10c0e23bc1a38741121a25ac3768783106a25d42b189b712f226e40b1907492f30254048851f214216c24bac90d11de15bc3a085c1068e25ac376857d0f0620d416a88b906a20cc40b188fc92df1c4c370496b812a024c051860701ae034c04889bd1172273430081630bc639ea4b3c6fd0f21259604a809313ba18f437086fd06a21e4249bc0950126028a477c96511de25bc49b89110ade25f43ce897512de15bc4b589810b8a0d244b3497592fa17141a485d31b66259e7118163216a15744ba4937927a15bc4be48ef92ca243484888b912f20254047809111de04d448881631b9639dc705813f12ea145c49b8ead0afe056c4b38d69105a11144b584731cf124de48888ef01a60324048897d124b07c40ec8e52921b0c944b08937125624344924e238e82371a704c4ab095213e41ed4de3878614226e3c783106a41d24c0c09501261bac0518980921b249c4ac8dd31b8e1d3c3a08de30dc61bec48683491cba22e470488a7129e22fc7114e098b8e16ec4d54de3811e024c17782989ba7023c04986f9217d372604780932239371e17790d4926f24dc495493d811e024486d4937864a258404780930122436449b893d121a397445c85d7128624c40b1809b1b8d178606485e09b8b1d041a88f5e927b035413380c905a624dc3c380d501a643ac047836b127a0cb46f182ef1ba524f66e482ef1b8924de848832512c2099c72d837506d624dc49e8dc91cce371249ec0d5005608f404980911c12398473582f9124d24de86c909b012a243447581631286074c45c893d0abe24da6f1c26f04d2378a84dc0d3019207c272dc32512c243648768e5b04ce03540648e6705a63afc04a809301ae0354872909b0de642da84dc91502c626aa75fc0d701a60254048909b0c0616b2733c0950036024c0158e669cb7099c04a801b012600ac72d90e31b923714733c0a3044d396e06a82670192023c04980911b8e0bbc72d827705a6399a6e4c08f012209bc1348dc89ba7374c1358ebea1e70b4c1c150ed8f3a099c06a80d301920b4c875c367070543964a1890d011e024c0488163013637146e482691b8d438e133908ca1b3023c04890d921b717540f681a6a1b304d447c856f21af15dc48048f991f215f44dd48b9812a02442e590d68eb71d6c45c4e5d8052006c09c4dc5811e024c0488dc51cb609ac72e50d78a3216ba86ac08f01260244149829906ea434e3c481a6a19f19e439f4d3d911a1ebc38f431d812602441998d3d0639432e04d89aaa187223444e864aa1830d444c750bf84460a6285ec0d701aa025404990b79c5e1b7246dc8db0f2142d604a897903a625f2859c6af12b11eb63d688e0a1630a3416950af82c60c741984993812a024c3768992a147142425450a18bba0d4482f509d8bc6165284dc0950122448284cc03900de427c45d49938146264a4dcc9b90ade272a849c6fd0db9424601480d30299423606a80c905a5420615b8205047d0ac61589058a0f72de45b283ab16ad0836105820d0e7d416e045829f210941660fe823ea093180c0668506a08b0e4c28b83dd0d720f5a1a9c38f06a51f4608a87d0a087023425d8894a0630aac0de904ea05f0c2c0a6502b83920cec0bd50278ea21e42810c1c301c940762e984910f15406608581c501c9404626a83e89fbf0abc1694fdb898e14127ecc2af05063ed60ff82649f5b00c47838f57027132c635986af19613e8e3728ec49f331aa435686a519593dbe35786511ede1db27c9c5210a8a0e6c39f4f3f80ca3cfa7bfc7211ee71ebc46247b98f720fb27a9c87d0f7d3d163dd887b0b0d3cfe03485549e7b00e4239809e9e77164422c4165836604540b24f25a18a13aa78bc09305720392789cf8d1e231bcc36d47d180ba1f42785c0570069) (q (ReplayFast.packedGroup 6 0x118c36c439f85ae0e7a180c1190602053271ec25b0529385e3178fa30dfe3aea6f2c0510165377e2118479008203bc25983891bbe372c425904d1086219c1d9857109d1377e2118479008203bc2af85650766377c2744da78abe15942b58cfe9b471bac32549a38e9618bc4d1876c9ab31bac7b8419b833602d26a4c6e50e3d27162c585fc934b16940be4249849242b482d45298a521cfa47dc1bb0a7a050a47ac8f5084e10b47a848f59e8e10cc7a548b5854a22d23d4c28901651dc623b809e8ce701a403387630d35104e20c841289db09dc050422d8f5213b20fac1f50459128637f8672827b04f46c9842b1e3504f620f84111b21037606e90a10baa174401180190271037609e80dd1a92128447d89a50bba3cfc206853711ea3cfc3b848fb80d2018c46885dd1e7e01946d48d5d1b5a182c29c89c50ee318843b889c90afe23ea250c5dd1e7e01a4032841f0862398472340dd9b4e107c6d38de5081a01a403380dd0856356477540dd827a12846d38da31bca103406e80cb00d2019402c8ec11c5a10ac07982a11c7a23b41778f8b0a0a388470b8489007605740d88e4500da410c3da4ec1827a177479f8e609b47369c034813d0bba3cfc6d14da79b4e04f2735c41d0852367a6d3c5dd1e7e01a403280631b4e3574730c5391271369e2ee8f3f0a6e24e26acc8ed1af9128609e85dd1e7e103406e80cb00d2019403184a11a92369c6c98d590822364428488ed1f16432c6b94da78bba3cfc0348da380ca107c71885391cc1352603490e5083e10c479349a580d2018c20f88d1082e36da250c13d06ee12824d0c42b086a3d2a250c5dd06ea189420685dd1e7e23d209ec13d083e04f40348065094210c47358e4692e30a9c82848ed81ba032c7bc44a1827a428425086150f3a103406580dd1f3a1412250c79d081a03740658069085610c47a48f4f21b6435a09ed0a1081a01a40318da311a2439488089a11b5236b42118d9f0f3a018c03482ef1af643b40328d5d1b52016401380190c563bbc3c5865906ea0f644d28d8d08de407425086fb01f60a846d38d49096200fc13b8ec111da04f44b8510180d2018c468840d082e10446db8da10f3a44023d9c7b3210d4406876802700321e2c32c90fd8de60f62777c02700323bba876c027003214c42e983d6a1cb01a40318d93082e365a6d1c40d01ba032c6d18504a1c736b42088da49b4742846d186f30c2d436641282c69b6b05640d681e09b5709ac13b8d78934b1a744d286be9b0f09bc6c34da3881a01a40318dab082e10446da8da321b61e7486c50db804e006424a853107ad436603180691b5610446d184171b6a103406e80cb21af1e2c7bcc4970a093bbe1ed83d70dee3de24d0c06900ce268477750d5886210d47a850a1a142251a865c1590a7623ea6f2c40d1bc9428630390a08827104c6d050c18c6a198a85fc7390e66154a7bcc02300323de409c4e798d921b1c31a86668d3b1d8c73c46998d3a1ccc34c47018cae1c0285bc7490f1d42d623286d8a14323fc2bc857b1211426e29a8602a10b169430050418df602c42565013871a11623e8c1b30fa13dd62e5878a9ebf19641ec47dd802a001c3ee4eb1807a01bc744c3b510861eda72dc7b510920fb2409c813013d39063b0832386461d626c1c6f90f151f261c487c8934b1d7c73c49a180d2019c03184170862360a411c823059123fe7208e5a91eb23d447f89c50af6268247fc5650ad2269247ac8ff11ea158447d4e7980d20194738c5170aa5396e72d88e90aca251a735c15b11d1396e03280691cb539860ad88fa9cb7155449c4e4181ba036403480650c0618043af851f0aa5388e0ac8d589c13173c3c54df58df2088c74482f09bd318d434d4de581ba032c28447a18f76213c20d83ed001201ba117c7a1045d378e39c873d041d372e1c4841107d936fe274904110cd36ee7e084049b67135420249e1850e0b4a4efc49313bb0e4423645a38b463ffa4edc2070479051e0d98115028d275e02e81bb210927461b5833e873f14841cf873e938716947c64233854e08ca4e0c19d1d4926f63108f3f1ec526e6369873e83cb07944c549a3917e226432549938a2e26463b3873e931f11448098454931b011c459498b8baa189a05bc1a7009a02da4c0c4650955244e31a891292f31d9c2a649758b6a178c2c9496587760f3401a495580a202ea493c09501263792492c37f11fb0b0c39048ef9ba609ca3bac9590eea09cc04a808f0126028c37a86df129e0a5c14c86dd0c5a1b9416182110dfa1c8432688b1913622c23bac9590eea23bc354895491df1a844868fa912c11dd63ba875d12b2258404a80930d5e028c4a7477592b209cc3ba86af1ba6253a3bac90d0d4225843acc79b0ee909ce495890d0eb21e74139877701ae035404a80930e661d744b742738eb224f44938273121a261c49188ef11e3174c3ce8f9c91df02540478093012226d404d80a311de23f44e848ef93b626d406a80d3011e00b400d88b913820f741b383af06a237d23acc27311de24343ac88f1117227444c38925026a248a492c9b5011e024404d88fd82c6372a478c0d70192025404785d70de612ac6f184a88eb309cc4778987068e275c49382d513821d142de88f111fa2784374875892271ae43304759812a024c37986df0c5a18f47ba875913bd) (ReplayFast.packedGroup 6 0x334a1d6c3ad190148c627e84f501c948be2b7857d14c130962db8c24a45b1d8c39f8ec18c7e3b028a4c34d22921652915d1a1006948a62f58890a44f015c1ec8033044d224645f88bd11023d744488594a44b16f45ba522387fa112a910c5210c7e465a90fc5211e0d487684a84e8a43720fc3e04249853e092290cc5770aba29a290bc3af075a31fa4dbc4c90bf922b64db88aca42b441c44585eea4270c8435d8fa6a423226c7d1520f8f36483619287ec8e531ca47b2520b84220bc2687c5e30bca343a904c5bd20c1481e2f185e514cd48162de85b519e9480e2de85b519e14806458872287430fcc1d051ff899e17f28b1c4f322c547f67aa83d8a3f70a3c205515da2ba19428fcc2bf13b547968f28c830aca28f28fbc5dd0f65479e8f38c930abe290a8fac0d10c0547ce2bd8c8ea29716dc288914b0ccd47c62908f7aa3df038428351ed8a420fd41d043238ebe0c8a8f5c5210e7d47a64158594a3cf156c2ba8a68a3cb15842bd8a5aa3c71e6c8f0c3250ef50c0e181833ea3bf0f3433251dd8e6a16ba8edc1fd0d3547663c28384a1bb229c86e51d78c6a45e28eac2bf0479474e1fe8452a32318d4332517987fa45e2677c5dd216d32ee8c88cbb0b7e16d465c4cbb997616e46774f058c6a3c128e8cc770b7e321a84ec5112139472e8e591c0a39f15bc2b98577148547363aa8790a39715c42ba8ca8a3931d8c300853f09ae1a7a2b6cc2d0ada301a8e3cf831f0d47162de85b71a49470e60c85731801470653e8a4b0ada299222fc4c908be128a851c08f012a032406b90a2a37f46c419f51bd8b6a33da80ac2af202946ee1a08343012646c28dcca190aca2f728dbc09101260d0a8dac57d0ac615e451f51b3a36615ac2bf8c92a367290c2b38a68a3630b94173803498431d343a78c20a35f0cfc36a873ea35b0b9431d873ea3573dfc84351a98dfe1aa438f51a78d361a5c26a816aa2ab1bdc8aa4e5189ce39428b6c51522d9120e273809b0905469601a82e51dd5468e37689a29a17178c68551a18eca190439f519f809a0404059519d8bd6178c68c519b8b6a2a52689c5eb1a2546662e585190a660e4402a83d8a32f1d8c39f5195a32a2bc42df8b16a32b171c2e08cda91c323842df85c115d538162e38a9691c333542e38b109107178c44188e10b2e2246448815f1c09305e60b85b51831464e37688a6a32316dc2e185bd199537c604d8df0a31f17943c7488f911e22f283cc62f0e9641e26fbc6690cc60f446fb518d8eca0c6a8c5c51f12f146263b183fd0a99461e02780baa30b0b7c1ac834090c33db413f44858136233c430848495ef46148c38ae30b7e2bda8c3c5c10b8e32ea8c2c5c30b7a17145745183809e02d257fcaff0b8e330a8c0c4c50c4145fe1618296a2fb040c05a517b8a4e05e42d551798ec61a528bbc44b0096114a8bac33f039205f27decfbd0c9945ce0578296a1b7436c2aa51718ec61a7a8b7c16315b545b62f58592a2d71d4c2f59060a2d31abc3598adea2cf1b944d14d0b8bca342a8b2c1690c49458e27d80e4a2c3148401a515f8a5a457643a889ea2b71aa48a39139a27223828acc56f0ae6329a8abc7390e6615328aac3c51225454e18c9151838e04840be514f821a14228a6c6af0e41452e1d1852ca293057c1a04dfd9bfa065a7f8cff10a593a16742852ca28f1d4437f878ea25b15c48965145806a0b9c468c5230e7d22ae46888aa9a2b17ac68a480781f6201a8a1c1bf070545066368fa318d544fe168829aa27b3d7489b513b878a199a89cc8c1210d44de37f9026a26b06fc0725133914e22fc84351318dca1e0a897c56d0ade32ba896c56d0ab228fa895c56314b536fe07a8dbe87c703ac1f14e3b8de638ea823c1b1208d0fae07a83ea9de703d47794e178d46385a4d1c6a5134512863a884a08f4303d43d0503180be40c2781c0f11e05412626490489073135441c47ab81ea1eaa828c4d920a13bbe1a48eee9c7b1bd471e44ed807e13b2209c4210825268620f89a0930317344c04cb18d4a32c2240c0ef0901166e28a859a8b2f16d42cb4d858dce361269dc0ef1a75235607c88d488bb12e422e48d38072234a7eacfdd1fa93e962da8fa4a237173c88d4e6189623982723c1cb1c8d44a60e589a4a083176c82051278382053a7d1c6a31f45084e0908212917703a445d4e198de23862094c1cb025144963cc87ec8c47072c31144e1809a1382204c2b70811447e1ec8532845f19c4117511b82ea16b288cc7890f0a188288bc4d7221b0aec07251098dea1bc44bf510183da262a876c1fd0479439616f8316a1b725e47c147cd8f9a000c00787b8a1af07f412050d58dca192a865c6370de2198a850c73d06351f7616c8340845f1f74117508589ae0744300423383f208ca82dc5b70b8a170c5734f9993ce27942b989ee94bb29742dd89e69a6b1ac47cc46ab8d621aac35a8d34a0a3106c47a501d8eca18d434a4ffd96c61aa45af48d19ffa2342455cffd115636da7fec41f21a93fe65ae8f998d6a2e8a7bcc3af075a2d527a7c6a30d621abc6594cab995e3e6465545a38a7e3ff2094c1290b45011607e80449e97011c7cf4f4983fe089a793c5190b553c6e0e58ea49ddf16ec7fc4eeb8e7e3d54760c64100693aee1c78f0e9cc30e2c23884589b671a046d94e47899e4212722c6f30c86))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3c6c580db13c1016609793171d5e125c37185d10f3a075431284c9031a063c0c3930d00b223b49958987070a0c940eb8908930f043c2824909864a42ac98e8a4a83af0d342ee8185012e02448158ed7070a4c54177829280b317443ce81d50c4a07441a6812f262e3abc24b86e3099217740c6818f030a4c34303852b088613fc21b898701223a94815817d22520d6c1ac8ef503a60a2c1f7905f00ce01640eb8909132e04fc4e443ef864a3f720ebc0eb010e26d46b08d5d1aaa354c6af866f054e0e3425c83ef109e413443d904f03ae16224dac0eb1369261e0ea879d0c4a061c07586072656261c9918d4f136b057498f8f530b11261e0e8879d00ca405c0a68fdd070a4b5c76b828d136a026c4c3532b8f3a0754312834d0dc617740c6818f20bd4c8e075815926454c5682f9314a6530aac44a53278a761602992c4371d754c8e6da87fb20d221e498f85810a7635aa990c38d09720fba98fc03900dd4c760ae81591a9d2f0637486e517814c6e06680e10a094c6629d8a3ea62f07543ce85d10c554c565e2809b19014c4e37883d8a6230b54198530f909a362a986c1d50f3a1744801862aa6172b642f18ad691b303e446c42b7840a0adc11e50eda1da01240678fa0a51304849445309899a0e5c205530780a6442a6a0c4171a814b0637892c0a60b119440c53038232054215fc2bf04854c060e68152a30317cc8c085a8a5ff3bd46c5884d06fd4bf63b183fd0d3d208e079882300e113ae25884eaa5f71e643f552f98ebe1de297ac4cf08d9282e97a8a110ade282a97bcbd517ce15c450c52f58afa2f3e2bb8bcea5e71bfc3548dc4a5e31bcc75c52ef8dfe3b1496f8899124b0d344578924a5db31a41a88c28a56b43bc8d5834d25694bae2eb84aca5d30d341148316a5cf11ac2d452e5837a0d5480752e38d52421a970c5230aa54b7e89b905d1f454b763498450a5b70d2445352d98e820d242e39132a5af0c7c08b500f81f612d480752d580ae4a02746c48d1d1920ce4198594a5a719c43368f2a8f5b1d543d68ff2a5a306fc0bd50f981f643e2967c19d02f9433602d90cca59b12fc6e552cb896614ec6e552c989720e341f652c7886e01d2428c42b08ee2142962c60d03623c0a961c12122510dce1b9878aa58318dc36d4f278b963c9a95fc63d1b614af63a987ad20f94aee2df88a6a573115c36c52b781e2076c835806e882b10547a64f739ee61db295ac2c306fd36c637a8db092270f244894e178ea2385a3d0c4b30f4149460589250a47f173c91f51018f3a4402715c6f71c5513b607684ec93031bcc4c04d858b7e361294cc5c92531087637c821c9d23172c74850398232449a7d6c0331f59129e02e9038894b129c3c484a4a567109c01e806e8f73055c3d0841b1f8e232c00980050f711f4604487d0a56301247fa51938e86464a957c2d1059e0392956c5b90f453f9602a8fe502710f5e02a83d6a5570ad480c513f8bc63fca052c0a5227d4aa636d84090d3d4a9e047809509554a960a4831aa54712ec2c89012a4d324b493449a78c720f0433048f7934e15e42be88f6934f24042bf89a6a5431cec39983188d231a4439f529f8a2214b28e8d1d10b7a170c63c51c38eca1a6a2b6d1c30ad9087631d821d0cc5472e1718ffe9a4b46748e58d24a53b00d40b891baa3d71d9c8f5529b85ae3c1a94cc5f11d5146e68dc8be691a31d8c46852978122024c1a25281812a4a0294ac1d1068126464968990a24344842d692938992180a948c699248a031a4c8c51f13214a3e15782b50db54a361578264a5170d348775289838e053a943c30706814a1602b866089030104240528383923ffa940c391006949b69368c3b0ae63142936c56f24d900360a1800d112949fe1a88c36a4fb0e74236527186360c5c0e6814ea387470c2bc9270a3e349cc93491f099ef033467b527b857a08fa93cc4d3080949de29e87d0a4eb0b5c405527385ae2642405c80b062949c65fd8c010ade301a937c765125a1cfa8dac38f24c546ce8da91b2a4db15e461b526b86360496092873ea4d31d9c46852678cc618e431d9265825600d2931c2db05ba00d2496c2e1125949860708404925b0b8c01a45038992140a06ec0dd125947ce15f823e9487290c51e857d190d290e2bb856f14850fae0ae83eaa397179468851c1a39647048f98cfea4bf05cc2d7525d8ece148c171873ea4b7177489c496b816225aa4bcc9790ece481e39e83168adb15b460f51e5a40e29cc2f58a68a25b44b48f247cd80c21f3292cc7690e7d495e02a83d705ae3d5273fc5d51cfd495608e811f0e7d48ce3a49232a4a7071430152518bb618a27fecffd16c1493e0918552a2d716e48b55139a27242da77ac35b1de9493637a924b8baa35f2924c25b04460b646c582f106d238f27f8cff10b29490e26984528ab7490c2ad85750abe3262923d2470ae615dc5045247977e15fc5054a5b8ae615fc52d52458ec61a5a921cced14ca15a4647455b9496156c53852418aa60e9c2a6517788a645dc7d0523f82ea16ba91ec7350a6548ee24b862a9a730e3c20146a78d4e34e291cc6b30d5e2d8291bc7650d2d0eb61d783aca46b1e740f685d50c5519ee39f85531f2619ec38251e9a3d222da919c7530eaa308a7fdc75d0f323fea67bc0d10c09330e67b85b70b72330a67bccf70b86) (ReplayFast.packedGroup 6 0x21244204e898932205a409c0ef259211cc4094e6f8c5e430a724c0f5256533ee0e8862494c733ec2be8a629c5b15bc2bb8a789c5315dc5354e23a48a45c41fe86c89c431d541a8834911b5384e37a8e0f8c7a1b6a706c25b04c6089a6d5c5d725e1365619e8623235d363e08d91289b1b493c9204d89a4aa00d26c3c317063607349358993029d206640c8f1b0b5108f639f869f040e08f2184c01f20e508f615e8309047935fe02680ba9af70af4019823c9af30b6c1784d718df2088c8604d6f820a07c26b6c5d7079e14ca6b5d2690069359e26b92aa9acb48043284d6188ca446a6adc4d7099e1f526abc1cb2529355628f927c9aa3183c0ef49e18bc642da4c3c5c90baa05f2490c5d112230154299490f86a20b5419748e78dee19a2285c6a30dfe1d4428548b58e6a481a3c7c08b011239ba117c4c1045d1ca601e838b08ee3a24367c0e900e119ee2f18f5d10561ca43c745898c42043431241e38e8a1714453404380861c4a0b2c06d17462ea43518ba681333dcc391406d80da2e843548b9e80db1a943578ba480b304d4986809900da093c02c860703c6099c0b280eb007e02743e087c720de1ff40ef81a9018206bc0d581ad263a046c752832703ee05746ad902b1aa9078e986809900da093c0f18164849f057471141e38c0e4c3402c81d50f3a17443158625013201b40f1803f049e09bc087815902ba3f7c6aa424f81d6243c488809d1dae1f1c3fe81df035e06b40ae8d5a83c701b404c8059261a181c12781e303aa1e742c1c2ef070905961778164849f05740ac8d5683c7078c0b2c15d02c9078e07591131e121f1c06087fd03bd05960ac8d5080db3abc09a858313c216244c3860700b203ac0f187f90f8640a404c81d50f3a1744315862509924c340eb83850706239c193835905de093c889867b02ca1b3c19d806d124119ee6ab841f1c59093e24b84c900aa0c9c814852f01d617441278d4b0d9e05946a8841f1c41093e989832703a222d482b824f0cf619fc2a98f550c0a0ce42d7424f8f86414c04e80070072093c6bc4d5f805a0f62473c5d10f3a189431584c903ae0e0c1c2852f1e3616bc4734d538072027233dc67b1aa5239e24b84c911ce14126a9cd7f083e3b32473c0cf03a233dc1b383070aa519ee20e84351b5636322c1c58903aa1e742e8862b0c4a1324297809700d20e3c7e685ff1d7617e42f88583127a354c0d345838b0616241c781d50f3a1744315862509923f3429785ff00aa03ac02c860703c61fe43e18039013e11bc1ec86350e7e01a447392628b0701642c1893d11cd160e2e8879d03aa189431585891d7617c42fc85350bfe0e3c2648fcd00d22784303805901d6078c3fd8879207a0264297930d012e14ac6a981a70b06357c089811d0cf606b40a1467b8e7e19ec31a8d610d6627b26afc38f00d2015401a85ff09923f3416d8eea9abb04540a14d5380aa046c8d28ffe93c301642c4813513c91626303805901d6078c3fd9069013207543ce85d10c564c3420683c9088610dc98f860703c61fec43c8a050a56181c20689e114021abc2c449e19ac24c9c6d649878ba21e740ea86250c563e0402c80970b4a069c4f1491d822a059a04cc5d10f3a0754312852f00b203ac98686070132078c3fd9069123a046418f83a6923b1e741c0879d0ba218940e780651239248601f91131b0e027248ec79d0ba218ac31284c90f160e1424b82b321f6261c49e8921081a0f242218fdd263e247449186af1b3502663ce81d50c4a073c08c862b0c0e053c2f8815d1f0204640e7814f0a6a0e9c3b392c700ca132402a80eb012e07544f081a7063e1e2c96b8d691b2636541c28381092e0a340d582b321f624540ef891101321fec3fc904d0f86027c2378987081a4b22106c20d04c927860328091030605f4765835905be08347aa929c936b1bd46be4997899e16944ee401783920cec00b476f899e277222ec79d0ba218920c7c58b02f901664da930d030a061c02c840d262e07543ce85d10c0e14ac02a8625099207440eb8997064e1e2c1c2849721561b3c08d902b02fa0ce4894858b03a63aec036818f1aba10746b0865907b23d543b786c8831f17741a6818d031e03ac6da81590ff61fe443c905310ae27846c7845d1b19278637189e10a76362414f81f705de35ea4f0d05f0b0501b685589e100d9353e21a841f1c9101b601c80eb02ba107c6da806d03c238b471487bd018209ac86c49e1807203ac3fd906902ba01b2484c26b053e0b1a45ac6f10dc20e541ec46cfa156125c02a80eb0c0e242498e805d035a07843fd87f90fee41a4829834f1ace27846b286d10d9e35b445a8d7093c309ac14f824c939308343f249978ba21e740ea8625030a3c6c98b8059081a03ac9868187136a13240eb80550c0e14ac3c58385092e42ac98e8909035a07843fd9069207a21e44e48ebb069e35ac4cb853b0cb2160c3b586c89393125c0e884c9081a14d40a282f306ce033c2824909881a353c4848435071e3d7c70949b583aa1e742e886250f3a07542e8931700b2103426481d70705265e20f841d1add24266a7841f1c1d075e3c58497130d016698b8187030a4c340ea879d0ba2181c295862509923abc24b812f00b20e041c1831f021e261c21b81d7074e4c7407593231a9e383498f88ed835e43820ebc1cb1d4a)) (q (ReplayFast.packedGroup 6 0xe541c7854d0aa6073c0a6830113251ac616b91f08bcf1bc49b643a98bba451a094c62d0e4e259c36d4067a0421ce4982404380863a6c16081d1275e069c0af834d09ae1bf42ee806706ce05d419c8605210a1e741ab8d7d0ec61b8c37985e70e7e4a54286862b09b2043c27f83850de204a41d4879511c61ebc38f86a10fd63fe21d4c79d271e1e5446f88e311021ebc38f86a10d621fac6508cc30b2904a63ce83a902521a843f58797191a1acc68447978f2e21cc66185b70d66327a439c52d10da3d7441590b70b2a34aa1d4ccdf195a340c69385c307523fc2094c1290f2f485c64683ab198104a689c8129064a3422094c12918fe15d452b41298b8614b4439886d113a3d749bf87270f2d019e0218e9b275e069c1ac812906ae1d942f382d70e7d010e9d781a700864ecc06593af09ae3ae447f879906ae3fec37985050c55010e034806703a20b0426b835700861d8c3b2860502ea0d9a9d9c34d0dfa1a84877895c8f7312cc3dc53b1835a07729d7c5cf0baa421274dc1d11d3602440d3893d0b9e41c29d6c51908ca20627f4c63720421bdc9b68981009e0a247f442bf8d060afa9d5c34b06922ef28dac069236941ee0bd8181039616a271fc4db1c7d3de67bc907b16d54ea6147816aa74f007c0178138a0f741ec7bc83a916b94e96098812b1d813de67bc907a9e1312fc306853707da3c242c053a39f1a11349d0c4c508d94d36215906ba58a41ac9b04f3b89763cea72dd34d0966396a8b0c11f22c14e7e2638554a73b1bd475c522b85ae4a6c915539b9b9a088c9145399823605f28bec04d22f94e5e08d81bf02f94e5607f80b5809a02d2655c5270a4a3dea355c6df053213444ef46a799561aac35386b30d5a34ca353c6ab0d4e34da85ac6f321691a9e32386ab0d4d4e4e0198265057639129c8c64520414e3e35790eea71b0cec094538b805e007411348b3809222ca9c4cdcd0cc94e1e37a825b05314e16273871ea7071b9c96c537f875e368a8efc6350d72477a256c7870959443e02992d69c5b171c37387a29bcf3c6477e832d1cf937861fe8de89baf0b5c18f837f0702443c18b4da787fa155256bc5c515ad32c66d3937f0aee15f46744a639c5a298a134ccb11bce375c1348de0a7031e141bf537f9b4e34646d3857119d9348666886eb1a4d343668685e51a4148666878d22a25744ac53e8a650ab229c28ffc1cb23fd472e16f91caa25744ac90c8a5ea25715bc8954a59949a29442b78a58a6fb3f44301537b8e6a1cf418c51f3a3e61b6a967c64323d522c60df81f0903f1b94351862f0e3e22c432544e58f821ed440f88bb0d9e13941644d73849e35ca242c34b0dde1212430c34b0dde026c2e38860a4531be43334df98e661cd46fc51c58a2a48a2153c2ff0a723fca0fcc1f9054e092a47ec6f51c260a5437e88fca37b1bd412d86dea04311943f44fe98166040c7f44cffa38a46f467f501b8f0e1e1425184ab020602ca4b5c6fb12d53d3e25a81bd11293bde16090209d87046c9674ebd81ee406a658ccb11dee09bc7614cb184ee09ac75e43e581f20f92655ccab19623d3c65a537980a24a029bbc71309a21b7a9bac6f30fa94dce0fe8f0aa6e30e3c0b55339807a109c99c459f8b3e05f29b7c43316c14cb628293690a121bec6be50cf8862433a103c207047d3bb60258fa080fb01f4776932ca6a70abc9a9501b854a413a207c4b3081e406a867c0710f7e21ac867536d8c6e199a9b5c1af03c136ce1c78db2a6d314142e98508a6cf1bd414d50438362410a348d35b02851a2e3458690a6cb133437050a5836242929b1c43d1e1d4d86078935f82ba01ba9aec40f006d4d6e80f90b8a6b318f436b8696a6af1f8c42983f0a6ab14f41f8535385060b4a9a8c0f521994d3e0e68154a69b106c99c534b8216376a9a4c4b10716116a403c719100d04960918124a14b12d4852400d90ce218c81e800ca68f11043438eed08094d160d782a311294d0e04582a9209d1f8614787e09e173d547855341839e053a99fc0cf01a21c4a99ec417267700ec99cc0f500e14cde07d871d09dd4cd6090902aa39f10ec03e50cf8c1613ba33fc67f219d36ce21c8db2a3834704521ca43239e15fc2bc8a5ea6670bc470ac053027135ce6b9815b1c29123e24781faa5ef282c97b533182961d9c2a8532f8bb6128a996c02108094cae02b83dca13303a484c44eb88e213aa991c0f5086213bc862806ea62f004c1f65315868a072419f5313842238f2986c5bd0b822a42963c12702f54ace0848080a557106c2078da48b3b123c2ce876e997f17142e38cbea52b145c8cb524f886e19824a7c937129d42ce37b90b29d330f2474c8eaca167175c1e792a693970f243ec49ad939626b42da89aa939716e42df89ca9d0b1bac742494f929e42cc92752698dea1e2a47ac6f5124d1a5639b873b0d291086350842111e9493e4b086a11c824802903c5150b2948063d3877492df035c06a8095012625ba8ddc18703b91e9e04980910f4d37de37b8df6a35f1cdc178517187be1c14254514d8dee198288dc5c7114d444e01a8179237543ee12d8e3d21eb0a6486cc1010169430e7e180531c1941ce1a585c1114d3f7e372914c9ee743fc1c24f6f89a2415a7afc4610db13d4e3728f6e9e13212443b4eeba1ea4b22766c1ed0c493aee12d8eca9d4b) (q (ReplayFast.packedGroup 6 0x38fc7038dbc847f43b40248fa1019e41643b2810901a20334064910521fe440c0a081fd00c608fc3c7807d0d7219f4341910b05ae0c6408d823d006a3d5c8b0802d0a4a0e7415e859f052e1e146dc860513162b8a3c7c0491f42033c82c80c900c61e3c08d8ec08f1f01247d090ed019e41643b28109019205040fe8d8907ee112a11fc0491f42033c82c8109028208fc3418693089508fe34590ed00923e84067905902124414881814100c608fc88582d70f1e487c94d802d0a360e7482081a70baa36e4571cae309b638fc703c4791c952b8e6588a588f1f43b40248fa1019e41643b280c903fa18f46c4468ba1da01247d080cf20b21d9406481fd0d1a0fdc6c44141888e050487682d721da01247d080cf20b21d944a7806326e618f492a44a795c62bc42ae8ae4862712dc38c84ee828310ec801868b062604ec70f815902823d4429d811b1d1e047c0248fa1220a033c7039059030e42dc09589e88283387c08d81130d160c4c0d690ed05e610ec2068141207a1fec2538e870c2235748828dfe894f044c0d682f302821f8c42980f9023607f425984a70cd63962253d0810f1e129a70fd0ed0092387c7d04e598a760fc270fc1fd00c603240678e1f27d90c4e87680631cb222a408c830d062603249b94e5985de38da70fc76520b1374608c9089029d1a2e21d90971d56400c75984b3009207f403190ff21da3e848828e9d05e6032406780e71ba24164043876527da044c17181190236047c70f8e590d1614ec0d98eb5054a41929f6c2ed1e154fae35e93bca7d318ac0e28620a7cf18dc9d9d3b31d914f962978fb2a7c7127c40b53e1a37a13446d8531385864c4a9efc46b23614e3e0ec8ace9c0b16fc70253478dea191412c86da8d23056c348511d84b64472845d38f15de170466c46878e82422a11fc6b9203901f622093470d0e00cc03e80cf047d4f767d79244a22f024c88b4f0d81123c329edc5391aa5410e25880f920863f129ecc1c906724b1a117c0e9045d4f5e06680e10a114ed69da8fae9b13018c0238d88a7ab3de479153d38b8e170c56953d18a3e154257fcaff0b8a170c5784bb386962eca6e1c09b1b85201e25b88069f933f246a953cf81160a7c82753cd821e14229e5c535236632a42b28a4aa077404c81d92c8993346cc5388c990af634626f2c4a91bca128a9e4d3c919c21bbc5f653c98dda1bac5e553c78dda4f163758b28a78713444ee53c184b2083a9bac46526e938ae6b687391c554efe86583c50d8d3d963a186e525b50cc6418888106621cbc7b2472389ce1c8a64dc5bb19354ef61e2858e9abf24b401a86451325006e00d8d5ea7771ae486053b989a211b2998c5f926614ede62586eb18e14ed693c90bea7671c443ea524f887a493a9cbd3970ff520ce4199310a75f02242c884bb24294e5e81e8d52869f03a41a74f879f0a3e1a9cac5171d593e1e28b8f871d594e3e2df85c71629409e7ae9026a70b1cec103454f8a3e153a623cc430ade311a8b2cb6b0dca2dba2a7c54f0b510aa615582a91da1153e28f8ea90e12153a4b8d2990be245923efd311065e354c3ef8970a69f048c9a7537d9e364b4426f536da0f616ba83ec35120f94d561a88ff29abb06ac6ae534d807a4d32955c4bf26a9463e3a9918e88331064955490981da2422285c6e50a154d7607990b8a30317248c050f9896e43e2809c4b920254cee2389348a63f10cc99d4ecd8f3a3b3280ac4b326b90a161429014a59b03a498f46cf80721b3a746c4c51d194ac629b92cc9aeb172c6ba527783424e527d6c199272d163e378858e9243145c4904183838e060a744c1031d1100b60168fac873f1d9c1cf526b80c64ac28e4c51f2391468625f92769de70b8c93544838b82120a52dc15d1de5156e52d855a9377174c4dd4dcf8b7e373a22fc5cd08bd42762db909c85c30b848d052cf9922179464d510d8db21b7c26a910ca50703fc40b51ff886e091a0cdc0ff033546ee2d291fe9feb014c7fa4d5d81d646ea6a9c1b31ab9129e120823f05e60a74253433784d6354a0e6c065012607fc08c8053006a1f940e683371eee4b3c0a7459f8676046c941419f8396046c0cf859ea08f056482350a18e6a42827a3cf47083e105c2088da09e8f3d1c21584231b513d1e7a384311b3d4af62e887990c411e563cd8794857b1124223904084870af4121430186021fb28b9c6fb067a45cc8d84495892a07ea8f4c13f23d1485e2ec87d8900711544018452a3e307149be51e986a20b5495e51e78dce4e12763c2d50eb538463ce85d51d8e38428e3c5bb02c647a27bfcf7f0ed9465e1fe87630a2e1532899c74122653b362ea8ecca27b0d2c37487a2a15f0b548574e9b9d363ab2896c13f1b7116262c485050c4142de3b185529edb202c0a642818696026c2e38f6d050142163a1874519113fee37790729fe3119440c85270272015402689809d931b7c36c8ce985761c4a456c8ad0e3d320e37f881e94b728fc2b38a5a947f28f42b58577190528f651e855d147d297e89691e7190e297c2b48ce89d3718848e386249a5718d48cb4d098aa604649204cc384c6083a103c31906360af4103496785660b4c0668ec890e73a4c71281571b011e5e19081168f2b0c9417887370eed1ace89e88968a3b1bc428d851d1ef614bc9b643018a2e14cc02a83d90062) (ReplayFast.packedGroup 6 0x29125f9cc3d187e1b948994ab18b2a207640e834915a615dc7cc481d986e15dc513473197e60d2455845959a6a42142ca90f7191e32bc65a8c07188232843aa86e505aa0d4428885b7116e1cc47ae882f0c5a1e4419786fd048a1b6c379881ca16318f47884e1183da24f47088ecc8b2b1e0487b8c8f195e301c6208ca106a20d1c2888bc522de237c4378881216216541d6852ca2df44fc9268ca8a1ef45bc8fb90f70aee49fa8fbcbfb0aee286a8b7d1f721633b348e050afa1621eca64ed16f193926be4d7926315a541068428c8f195e32d46038c4119422b844d786e5215d2f068208bc119592b5656a8ad2a4c717142dd8c84a4c31c3c38880e4a25b026c89652398b821a1a87ecc070ad62ff2797c3a31ea5361e28b922a98f31e2414d4bff956216ec5ff4ad195a2171c2e08c7895a32b642df8ad08cf31a0c33c8d86928f251c87e8c7a9bd73cbc91c847308e237aa91ccf1d08f237b2797cdef1e5e11dc78f4e8b9d1618aa91bd2611eed3a7613b8b2683cb034c06f80e10392070c74e81e5093a434a56acae10aba2b525d5c1ef0c55006600c8baaa22f006488b4e3f803238fa6dec0191b7908fe00c823e8f1f00643c7459f8032167a658c0191961396600c8e589abf00646af4ff580323fd2886c0192219147600c851c9c2300647085173803245ca918c019271132ae00c8caaa45b00649cd5161803245820f2c01903c93b0600c8ec0a4570064916521f80324e92909c019245540fe00c903ea3f300649bc4f0b80323c2a8f5c01925a93bde00c8ef6a3c3006493751138032444a6e6c0191b99472e00c930ea37f00648df51b180324aba8d6c01925fd359e00c8d66a34b006494e51a18032499a8b1c0192501264600c89908d6300643584ef580323bd28a2c01924c544d600c9230925b0064496512f8032458a895c0192361444600c91a49bef00646fb496580322592426c019109900b600c802ca033006480c4f1780323c5a41dc01910753b5e00c8ed69efb00648884f7b80323dea7b1c0191ef9039600c80e49eb300647b14035803200d27abc0191ead3a1600c8f58903b4214640881d1d090c669448318a1ff036c6d850fd8dd61b9463f50418dda1b945e14f678b8a170c5684f3f8b8a16f456c4305860a4c0274ec01901c24c6c0f24ca38df63ae264cd12f19452b5e31e92a8935f16dc56b495d8bb64bc24abc6fb01620a624a8cc050d5e301a4a5c4d90bba44024a3c6e70dd632b249cc2e51267098c19f49078176255402785e6920b135c89149038de6119481086dd0c7a0d5a47fce011ac21ce42e684652042005c2d648e98d8e198a40ecc8f075a32ba34ec0190b3e4b9c01a417f81b61cfa092c8b901b7006440e40d9a7963262065c3bd0f6101a619d817e80cb0064098926480c708e491b40278232053a012c125029d0066034879500d20c9400c40238d464bba00cc21100d21e6c06c80cb00ca018c00c80250046036c3bb8fa91ae61cd43a386a1026a07c42e88ead0f160e8c32e8027208220b42ee8227051a0dfc1a6879311be22644d7894a804f01a43cd80230196036403280db00c635cc09a81f10ba21e2c7d487770e6a3ab432e8027003243f206dc06911fe01a47d486a10f361ddc3ae8735004608442e88ead0f161974371869c8047008c47f80688047008c00c80db03da04e234ec0690f36241448192ef120d036e034879b01b61e242e88e9c845f0ab4117467387120eca06ec2230df223e2034c95d128e257403480dd11d224cc474895d0ba21a742b5893880d301a403289571ece24e479f90bf0bba19cc8ad895093631bdc72749af8ca226bc37589b0928f251c2be88e8a1db1bac95650e98f0e0e12701c47108f2380a858c5dd1d99164e23885928d3b272c34e86c081b7036c065878b21620e1285bcf5d26a942561a491c6a0cb1bd436d505186da1e2a821c74b0d0d227e44f809b0fe6065a820d2bd088647827fcc1151ff1407e2c5846c9ff3162c0b34f678ad623a2499c577126526be37286e7135d3d4605886fb05353ad680f8d529d3f1d743bb4e9d8046006473f81389c1b38346c54e8f8ba218826d6c5bb25b5192e31786a30c952eae0ba8bab1c4e4f7c91f4bab8e7a167c556c2630689165605885db0b1617743c085930b2a115c0af90e912d5083639f833d041910661a383491559105620c8db7082a3d4234ac73b0e6e1cf434d91f90d292a8e1a383491545106682884191b592abe5d5834b155d1dce35e83c90ee61e143c38e9e9cb346b48a24e4b88e622ea71fc0912269387e3ce86249a6b34d491c8ff9174134d65d48d3516c522ce03e88b29c0f169433e45a18b42133c93e467da3960cfc7ff423f81223d9c3c79398847b4d5c0a141418c1e410a03ec2ef21da01247d080cf20b21d9408480c9212e08fc09d81fd00c6050403e86bb0cfa1a0c6de82ed06321e3c11e8f5709b61a2e67b84de828301247d0810902821a2c2254dd189820fc26dec7670aa642fc39e8cb09a0b1d0c3a28d049b1312c423984e9212a02826b5c76b09b532c68f58d6a95c702248d0498b830a44a23c7c73f0b3f149c2928034861b15bc5be423f847e43b418680491f42033c82c80c903fa018c08c8dd1243e00d211fd0ed00923e840679059242608fa1cec39d2535136e658912a847f0bbc11f42bd89b6)))) (q (q (ReplayFast.packedGroup 6 0x2eae94487dc8acf159c2bf89fa949304dc5244b5f8eca469c8e1851b071e3ab218cc2df06320d022abc7390d1a155a5a1c92107b24e5256dc7390a86470a569c4c7275114863b5816515b61d9c29086af0ed6253c3508b431a6a0ff45af8ad316f92d7e29086af0aee28125a1c5210d5e2b7e5cd857d14092b767ac8bab01c92b6e29086af171215ac5024ad985be0d648a9918494f72b6468b856b14f52b662be856314dd2b562bb8a808a431dac0b2876b1a6a14844d48767129e1a841fe8ad115a717443ec89211ce20ee40a480351d8225c2568ca01158315dc5bc4ab1a6664e9c551c1491b7929862f8918a85031bbc1404a49825e00d2523c5c90c5618942fa8f58948b15ac2ae8a60948744f459849b58b8a16dc58449a9970a15ac50049718472470a4a3c63d23c123f62cf921291ef15f450048299de649c2387c5d727591aae1b080e48a4317645cb806d05ae18f494a85208bb348bc5cb45218ac62e1200ccd350031066e290922a82e3046c09c4019a10e22fc00c8bc10e8217645e186ab191a04d456f834b03361bcc0b846ab8aee29222ecc0670f4e421c45e8f5d00322f045ae85d90de61aac78a8137025e1c3c7e1836d1b16098c01a8f5701951c3e3a482111e921c3a388c46320351c3e7b88d8b0d7f0d3409446ab96ba006484388bf0bb21bcc72786bf0d563cfc4148ad28d7f17643798e4f026a290a2ecc01917821afc89985d915a204d48e845d980322f0435f91330bb22a342e38b548d7f421c45f801916ba1e04355813514861e0484388bf00322d742ec86ab964e207454645d99782289a173d0ef08c2424a0b8c8a703c617046468171194d066e4a3911b18fd006600c8b6082e31e7478a401996ba006484388bd1eba23143d788bf1132019c37a825b0bb205c40cd8f010d561afc56e8ca505ce0b646c58f15262a291c0f8836d03b23a8a355c25b1e021bd495f88f50dfa1c3c3888e2f1fbe3bd423182c3067e45cc1a142e7994a15bc645419b80ce096c5ae86e50032421c46287af0d564afc47a88fd03361bf43c38fdf21de44e4161834d0bba447419f83432306013c17282e7019a1a740be46ab80ce2d7484385d916bd05c63ce8f6b0dea35f42e881708337096c37292bf11fa1bf47ef90ef05860d3488e83430706013c0cd45d9918a1ebc45f88990dfe3e8c9898fde82e3096c37a89711b160d3489b812919164dfc63e401980ce17640338b5d210e22fc52287410dca229c35585b30e9205c400c91d082e31bd485181708d5716cc4da45d9935205c200cc25b0dea176447b91b30a2e14cc099812d0746006487f80db1ea608443554a45826a29144d48c8d22b2157476690af192e17e42fb834d23621cc2522d1c10efe289e3a485d503da1e7451387310586026426c862a944f0d348574a1b9dea46fa4b8c25b12e24afa0b8c17104b625c637e928b1b1505c616c81311c4e05c487f433186920d4489f85e302c60cc446f49518a2e174474d48e58b9235f2414cf3f0b82321a40ec34b23251eb62e9862a8eb70d1c8c94609a59e178c2f58c928b2b04fc16a83510b2a1d6a153c3511eba20bc1538ff28b2b20a43d68831054f177415393108adb04fc2f587ac80cf019c5b142a782be3c9a033cd3511ca16545a1856d00ce0d444a882a715be421c3d988bf0bba20c4988815f02c62072153c2a70a32172c097936d08ca4662153c6e50c121e74153458d82c616ec6e342a78ba20b543a790870f6644cc45f88bd0bba20c47ae88270c4a188498882a71f063e1c2c68c9092a332b456d8a4506a215ac84387b32706325445f85dd18f6145c4188e01193a4c42304c7b32266182464d930a91cb16542b68067180a300c4a886e5143643f42be8c010ba21e744b88bff226520767938c9e8adb16542b688e515460d2456f8adb22d24bcc6e28add0dfa2072472c0670b2a2b04513834b176215f461d885f8ba226d240ece130c7a1bd43ea86c9056e4a42398c79d20fd165609a80668adb019c09a873080cf42142ca881d0ada323c6578cb5180e3104372875506a2217c41a9075121e057c12288e515c2171471086fd0dfe32cc31e80670dc2384c1d68c8108ae12145e248e5991e1b943aa835110be20d483a815f0b9e156c94c8ea919521774904485f91ca1e0c3c891370b861bf46599375190115b669a8ab1103a16548428749186e15b46448bfb191a0d44372885f106a23943c18791226e4f4c37e8c8b26ea31da42fcad320ea243c0af824510be4f4c0338c7690bf243c122907502be0d4464690611c4222342ee86fd0dfe217c645863d0dc2019c70984690db6115c63b8bbf0f0a1e242418589190d15b62ca8ab1103a30dc842855d187a15b456a91591872325a56ac3510e921b9456a883511ca1e0c3c891371ece171437e937515b92b562b7907502be2b542e2913295ab2b5494c8ad88adb15b461c8bfc987b165464c8c951873172461e4c37986e49b42ae85c9187230f694c85f103a6153c38483970aa92fce4189075121e057c1228066903b2fcc40e8c4106922b8240ec81d17e716548e08ecd0be2156a558cd3521ed16562ca8ab1180e3104570835106924102558cd35156216544d7908517e647dc61e8c3f191a321456986e502c6371a61fc57714920d444d786e5116e20bc9888a4102c63e6261ecc890aee) (ReplayFast.packedGroup 6 0x46b60298f48a34f451417851a18c6a4a528c5cd9f05e146262009240a30739648bbc21b00c9401680282b71b1545ce39b8d8d07ea45128b7cdd30df204c48d04d159a2a2b9a8b4c12f026e39ca10ecdd30df2269c10e8a4890a303a44284c958b92325263ec63518f900663b580188aaf1ccc2ab431381f60c4a19bc0e9066d350607c8d409aa303e46a847b981e21ee26fbc6b51bed324635c91d6884332442104de18d723782031c64100c501a60e480688c971b943254df98d7a37e28acc39327c91ad631c86b49a0b1d04682515386164d3a88ecef52395365619d8d9489cb03bc272500d80b64032180c75f06013fc62e68ff0890b171c242511b85ae4cca006c05d0019433e07a90ce900f0a9440351138f4e46b2428c04110a1396e39c91c88837106c72d40f781ee4d121f2c1b107c943fe8db9112a1f71bd487d48198b9a20626a0c4b31a8135460d88d5089071bbc241451d926e1472739cdd324592ece8db91be958b01547394aa5954a0d245d94aa5958a0d1c5524aa186922a82627cc4f0aba15dc5164c4f945615ac62750fd9eaa43de02a83dca12704dc8fe50858a2e490283fd0411d59416e28b8921025e48aa763c7a705b204bc6c34cf98b6a17045844c29983616f46144c258c56136a60bcc170b7a3092610d20319f1287e1a88ec68e9b1a1c3a6874f184215f450f50418772292280dc5331d9f146c5244b4793e615945a34b2588a23b3c2254a8b95220d2c5954a87950e2a2c1a58b249ee7440c7b94ffd83da175408d81a69f332bbc1a58bc89ecf2c441a58be297a32f441a58af895573d9c566834715553d9e1a4834b177527b64f6834b14253cfe5df8b96996f37848ea91d6949b29342b58cb69daf04bc28d8f7a9d470f842254ceb8a2a17ac8e34ccd983a15dc5114cb9844a477a63bcceb0b8e3332510c51f0be2462250eca210ade15f450e44a7a0b6129c2e385bb19712c8e5918c77151d34562da8ae898ef16e454a4b238b8e16ec5b34af5964632fc63b44a7a0b62bd42534d0d9532171c5b54d0b8692163259fc07d167d1a6634c8697264a48f261ccd0b18712ee60bb8bb90b5a1cf46ab4bb982ee16ba535c6a514d52bae5758bb898330d445a44a21944215dc60c4c3b9a1a178c68a4b4f969a1a945a74bb998762be2591ccbf15f52aa65918aa906922ee2591c34b068e2b2a544ca8906962c8a74dc031004204e274cc76307fa3a1628b8d089b1b1cf46c64e5985e204c48a24cb38ec60ff49c58e58981b32cc2e085c7181939c67028b690b822a3a575c5c50b862baa64ac1e71929385670a82f0946331742b58a309c2b4e2c70a4e59a4821ce48ed8e849c5f0d746c54cb3956616fc55c4c09996630242e38ab4996717142e18ab2994b32cc2e28ca49bc31d8c6f04c9d993a4c345bb4e299536171c5b64de98be22542643cc8705290f4e1e983c10069371e37d8f1499a3334457785b9161933462e385bb19a136f660985c7157936a631a87630a2e24849ca83c11cb1367e1e08d1385b62922210c5f912a1104e21084131b3e10946d44c0b8b8e16ec6054ceb961216e45754ccd8b763332653ca9d06962cd25d7cbaf06962af264ec5c50b7a2a5a646c5c926d92a1e1a48347150d31ee34a840122892d7e08c9340947f046495046b5877e4532290d25502710d9637c8d7c80fb1484350807d0d6a174451f83650d5a3a641e48ead0f0a146c4c790970c5613fc2f4436580fa1ad451f85210c6a253c35086f10b1e244c4d38b5f04720d9251fc5d10a42253c4e5851712421ab475686350782478235ac6b5147e33ac68986a918f5322654e86a9153528fe2908c9d044a329a35ac6b50de2148235ac5210d42430410f82250d6a32246468cbc8d6b148435090c1129e18d43588d6b0d6a28fa6b5cb7d1a2715745c44ceb96f61aa45be4ccf8702189476b862a997b32f45b9856b13f132f62ae857713f532ce5b285c7152132962e18a8e80fb01f43568521194a32b61e48c9a994f148410f82d7129e18dc6584ca580fa32843548a6299430c345cd4c9fa1920e0a64ec52119331a848654c97929e3dea356c6ad0ed63ff2356c6b50d5a2e9203ec5210d42326403e83c90b1d01f62908c97193235ac31a8765129e1a841fe8de9047201f4646896480fb01f43324c99993246ca64dc6a10b1d3266290863505ae4a5431a894f0d421ac431a87650cc6464437b925686cb18d41e98364992f14843b586f1192e18d43b286a10cc2244c92783cd1bd208e46448c8d09b5325e31a8765129e1a8428086f7229a43041df92551ef532562fa8626992716ec2e38cce9923145c9984c8d8c6e4972645d08123e532264a786a112ca37343304bc3978616f42df8b6497872f0c5bb4c87a3060a5a642d2d7025e3dea63fcf7b0c721ac222fc45f0c0531f631c93b4948b29147148cea98f715dc2ae8a6c98ef170c5764c419166114261fc6eb257530f60198021044d30ee2e38cbc9873344c68f4c379e4e133c5fe4c0787f245da602d0390629300e28b87d90bfe436a600ca630d4a17625ffc2d7063e4b5c983831697fb14642e58bfba6da046c2d74bc5804e0c6a5e1c5bd0b862da257ac5b915e92f0606691f4977f15f42b189fa9763146439f43659eae478203ec07d089d0d8e1b1836501c90a2e18b831b06c60a2a016c0210059)) (q (ReplayFast.packedGroup 6 0xbac4868325063e48ac36390cb0706145c35385011c620eac4558fb90a650eae2e58531075607249cc43ab8af628044fb83ab1bf515ee2bf857b173928ee96b8fc306cd07960e881e4803f007c51d83251c2204d452f4bab826a0f5231dc63b0c7201925abc4c70a112a3618f930721c528ee00f81350ab510b665a8c8109ce32a200fc98d003d0f4e1c18fad0fb903668c88a06803f0364192831f07a610b400f821f1c61007e00f842d01b20c7c19290cb1c6108567d69399263618aa00fc01f085a036419282150a6218245b189f50afa2d6a00fc42d07a6036451d82ef01b20c7c017801f121a0c949188e3094770f4c06c83250d92087c2f34a0996aa2c9c5b18a8d0b8e1d761a59132885b036417780d907a60c942168a0914760c2424b8e4f0eb92826504821501b210b429883251a9a1d7251dd0cb1413085406c842d0a620c943ae8609864a1b2432c8d7c885b0f4c019802f003e03644868325042a18249188d350eba36442e88f0f0f3a10b4455460981b20c942f386c887a71824504821501b22434192831f025e0f4c7184a0981b20c942b3460981b208544868608920f241c54e49e5826e48c2483c741172636b45a846099d9e1822361c5c7103915b61a882d50ad9182606c8325042a3ab43ae40d9931a03622c4d18506b20fa6944831481b3036496b8fc307d21d64865856700cd0fa610a87950d9224dc6cb85e681b3085406c83e90b1218246ff8bab1f52489c478875c8c1308541f48fa91d0516261f4821501b2163c2c48e831bfe30f409b8a491e923a442b380671fc638bc9cc45899f520fa61f4865d0b110fa610a83e90d921bc45ab42bf856e0afc96043e9990a08543cd8dab0d6e1b0c37889071d723dd42e8891b0eee0fa47db860913ca2d6c2b28b5893cb282451d8df113c9321611185898d921adc36140d9842a3fdc71c85891d0e036449b83c1190903668879307244e089c7a490e311e21bcc9c886451a72036436f8f8111553a1e10a8e838dea2d5e757875c8b1308547fb8e391d0616245ab4e83842a1bd47578b569c730b5c36486c70a3b1474782442d885a18aa718c01916c537fe3d382728b131e7475687350a361ce474885d105da04bc09b88291bae07f41b08fc10c0a16244d882269bdf423c83b4bab843e15a61e08a488acf159c2b44b57a3c61d763ae80d8949714c41de90a3149128f621280668ebb46cc8e846b78f363a7a117c68502b638c46dc822f1c711a160ad8e248cb74d4486680e91bdd194e00c8a4a863b3aac743831d1bfd08564c6855b0f2a08547ca4305a6ee1b6a10ac215064a156a15cc305175508563ae865b0ca6197411282b9042a1b1c8eb81390a42046c34287dd06ba1adc7418f4723e51ade6b986b720c63d1c51e8a4a8d6f0e143ce840393f627e42ac89fe842b0ae43ae865b0ca6197411282230d6e415c13091d7027200c408d84030fba0d7410a8e831e8e27d45ac855f16ad08569018d73042a482282bcd8b25820d6c9bb475d8d921b0c31e875d00a6148215cc2b91f2b478c2ad4f8f91e63e3c9bb86431f8123ce36d86dd012a036a15cc55b235e23cc192879b06fe070c7fb87770e6a1cdc399875d1e720d9c7ca90570572196c36d48f386ea042c7ec837b11e61b2474f86c291e7088c47992c0a4133d1c4fa5203864a1e6c1c251af8ab60c943cd8ff70eee1cd439b873312ce088c7ca4759864a46bc3ac51fd80aa14828fbc05507b73a6c1ed4f6980aa0f6a216c16b085a3f42741cf8b1ed137ee7538e831bf60c746d251f580a63eec39f8ff50c72089a8f9cb5916ae15745b1426f9d6e37641378ed0a3bf038c0688f3905a64e02803d00706f9476e1a48ceaa00f3ce49eb90070a110ace159931b06cd475e98182d71e59438e16b8bc58eca0c5c1b082d70eca2f12863d0c703e1418e3648223042a02f407189b127993c8e1b7896687d3418c1f48f46882b03c40f04413882610526c8c9a121c515a650385691715075e3ce837503ae35de26486249a9b395445584d326e1243618f87a7121902f608780bc80b335dc02c8d4c885b134c72a4425885a3c8c21984251b213c8e6cd84271e45475668d85eb1a5147468e8857b0ac229c28e8ca7d0ad2346268bc4971e29246e07180d11fa2246a687cd0f1a2d472e31f8641149146465a0813f1715462e5388d1903b22c12831d3cd229e0e1268bcd170bd6486279cc0e320c53cce08685069e5b0bc478fc0531f3d1a36346831a9beb0f2435c82ef232119be7968ee70cde3ce26cbc65d231533d67e8914e885b3ccc6cb842d1e3d2b166fa82231589259e1c28967070133c61d7886e94bb174497d85170ebe1f6421c8d08935f29742bf89ae960f33d42dd8afc911f223c3b645bf8b7e16e42e38b06988b31142e385b91591311662285bb15852be654a85b7152126d64da8cf10b762be258dcb1b02c6349a574c5bb0b722ba2867ca970b762e32605c4b5219d25f66058ab30b722ada437c89910de25f28e4c093011e0a6265bc6b9196d347e2e589ca9843308490185b71a3d26b645c89ac9623347c2dd8b10a38f03d4037504b8446374c6fa82f107760f348a2425785ca095c6fbc345262a4e6235ac6b51ef637da73cc5a50396412a473c6f71cf2239a8e1c5d113953b5e8598e2b1dae35b24f4c9eb0ac627a28dfc3c922d1) (q (ReplayFast.packedGroup 6 0x7c0ad873705b20b6c3ba806714923a141c7842482b7079409b812f0036016400f82f102b60f7c0eb828d043636ec1ff839b1d91075e86f8c3d0809056e00d86c703ca14040ad81d70a620a0c14683711156362c033401b80b2079400f8501026e04bc763821505da361c8d0801b0d9228f210ac13721b20164280801f05e20b6c10a86c9063a29241ec8931012a37aa10ac2f105b6007c10a840111de292210ac12f003e1d8c84241e5a382016400f821501c603847e8838506fa1e1c79c8a3b00a63b1c174812f00a6035c28b81e507fe3dec88f431d88021a5210ac059042a0b6418e80d304e50c7610a82ed05b60b6439b812f0a02016400f8a49063a1b1c742838f13ca28f218ec7370a2e462210ac05905e20854174c223050b34e471840d3812603240698c8703e2476210ac05905e204bc09b801f0a2e37fc6c391f50d8e1ccc0f28405071e3f9c61e41e58d8e075c7bd86f1134d075e913815a83370b5c55840bb80aa46d202cc059121a007c05d82150f3a393c7b5819b21be1e740f685db0c56189408781d70bf217c488e8ffd0509066e05d8059042a393c3ce890d003e1cc40f2819a850b3ffc869419b8f3a07b42ed862b0c4a127427e84f50be23ff48698ef51ffd02ee00f8325121a016414280bb025604d409882ef05d60f5c0cd8156850b01645d580bb80b202ec142837506ee1754143c62b0c4a043c2648504850b007c02c9217064a470205dc059017602f410ac059064a04d48e041578d8e432a05ec6f1249502ee02c8bab00b20c9409a80bb246a470205dc01f00b204d44868325063e14040f685d50f3a1cc431281d109921b2405d88e90a7e1414067810306ce3ff416c813124563e4c38240bb80b207b4192831f1a6a194c00c8caf191e3ddc1d6815680b3016419280bd01760a1417482151fd6268210ac059017a02ec142837706ea0c943d6821500b202f405d8285063a2434192831f050e007a174c491091d0a1e175805523ee04bc1de8d8721be0eaa142c497092902ee18e858f017a01641bb832501763dac10ac6fb1e2a47020ebc49d093607ea05dc059233e0c7405e81d706d20c9418f801f01760f4c25280671b160adc1ef876326b102ee02c831d017a075c263810f06ee2434192831f003e08543c586e3091634d49e682d303a64e5406f911d00ce15d42b989af017508562638059021e4da20ebc36906ee0dd4192831f003e23a41df80671b161f74109811b0aaa18247238285094902f618e8059121a0c9400f8215050e02f41b682e9044a087c11186c503ae0e3c86f840486db085418e90ca83af22ac2bd40bd850e085418e8059063e007c0eb878906da088c05e436d8cc643041b64287842a0c742c74215863a01641b48377121a0c9418f801f085a0f541848531164e29243c586a7071e075c45580671b160a1c10a41d783ae1402216c31d00b20da41bb8375064a0c7c00f85ff07a6019c3ee811b0c1234d43298019085a32a457081d91d65182631584df0bf2261a2ffc31d00b20da4192831f003e043c7ed83bf91d2019c6c587dd055e084c7be8554863b2434192801f063a0ba42ff431d8c122434192801f05d62d549d383bf0c12007c19282eb063a2d568d086c6964f0bac50cc12f026e361a4d0c9b1238124e64558dd507a70f4c21a8429085e3682474c9a11cd63642473c63d0afd15d65bf8575140d206610f86c58c6a15fa2ffc5ff0c130c9436445ff844a087c31b86c70aff23440cd80348af72d8c3568214884327747644215964e28243778b5480b30bbc02c415b8d8a14040ad40b38c7a4a5202cc0b311e2016486580b300b2085418ecfe50bcd085600f85d10c124e5202cc0b311e201620adc4131c6101661928d350d9202cc3ce831f003e01641ea815b03de3e0c10a8067063a0f4e1e9842b084636da1e9cda508623d3218ec7cf273e141210ac1ef06d60bac3ce83d30fba274428f918104c238fa0adc3d51a6a1b241c190ab1ef238c46d28e4302b6281c2b989f880b30bac19286c91a6a02cc3ce890d063e007c6f4812f084225442e88921272a361c5a182151eee32041c78e890f9e01647188d4f083e056c18e43dba48e2f542ba8a188177491c2b9857f22660d1c51540b3921a0c9400f80bb016638ac9d383bf8dee239c1df83d1228a00d408c8c7d11a223a21b6c7390e6618e463e92371a1102ce19291c1064a0f6c1b6878505d602ec486831f003e145c09781371b0e15ec1de8a4b0d921e1c3c28e31127217fc455903722e210140689347016517fe24493d70bfe20640a68f890aa915ee00f851707b61e1c29943db990a01542bd83da875710141d5457b817632142eb812f003e015419283a305d6243418f8d871f3638c42bd8a01140e27c48d18a02990b0c948e080bb003e145c3d840bb864a470465a80bb1fa23d6c1b58d4d0de232d405d8fd106d6007c28b831f1eb63534097890d026e37346cb853105d60c946424d978a661e243334d4d826e04bc00f82eb121a0c9418f8d8719020c9418f8e9107a6019c69cc57b140e15e44ff4cb585d62434192831f003e1e143c38c858a02470428b812f026e14cc91586c7190237343314c818d8e0f641c783ab915638c20abcea71b4a055c72140bb864a47041c1831f026e0eac05d80b5019e033471e8366875704dc097801f0a2e) (ReplayFast.packedGroup 6 0x1b2e026813887d30fa41a043f381b60fcc01a46c5825e04dc01a8f5520350c6e18d8a488d6b4b7c9748e168d4f037c405468d8e4e0e12329c62f0ce9135e26b8ec88c532c1c2e285b7161910b6372842d0dda15bc5e946098a32172c09a8bfa8bff28cc2bb8c528bef15dc514457b9836170c60745758b7a31a21bdd2051a4616dc67e40a98f4e04dc52486f306f5007e00f80a88ae7165458245698c7a45e22abd19917f9153e3a18e6e8a47036c5d844fd87864baa24ec3af22be4dfa24dc73707fa363224aca7b1e7e1abc3a6448f948a1abc6b5448b8b920f4a02cc05917e21b945f6442d8dda1b945f2442589fe18aa20cc13707790a0e3228282880344a483d401f803e1b94509428381b60a0c04988f287b705d42e7852508d616ba1dfc3bf07b634da1ffc64307e74e4c134428381b61b5436580d505050f7e1cb83f31d910f6e37286eb19cd0f5687a829487a717c42a742b180620ac21dfc6e70dca33821decf5720fd0eb63cc877687571704665439b8e761cf46cf8d96870b1d0c7de437b877a0dde3888f1486e3084c7f6834086db1a0c36d431b88d62ff2174ccd90ade3302159cfd91f1d0ac62358c8c851f06ec73d428d8aee2932143cc0506f90a164b78cb08507190c4798fc10e2509a623187e8842b068425541d787ee3d54620869a82db0ebc24240bb82da02ea0cdc78706f6069a0adc15b0dd21b9c3728bc682b7056c5f586ef19bd056e37586ed179102ee1ae87dc8153007c50b40678dc60c1202cc6e90dda34da00fc6e90dda2a0200dc98d00360164708806700b2007c06e91c080cf04d400dc01b0f3a016400f806725ae443c054876705ae3dac11180bb22363cb4291855302b6081a05dd093272902a600d879d00b202a41bf801f00ce1d9c16b910f25ae02ec18d81fd033649ec31a92950a41066e03392d7003e1d9c02c82d7003602ec983831a8177007c96b876705ae443c7968517272a264c7dd8657044d02a600f80670ece0b5c96b801b0f3a0164054836f03ce02ec6eb93951ed6088c84940a980ce006c3ce8059003e0e041b080a901771d9c16b910f25ae446c2908f2d00520c6c15886350aae08542fb91b0815317449ca80a924761e2a033c01b0f3a016400f91250176075c7b582230d9234d403383851c623e0c1428de91f0e066c455406780b2007c00d91250176075c11186c90f3a08847b58283051a3abc03382ed04d1019e02c801f224a0dbc7c58d8b1272019a134c01b0f3a01641c083d5003e4494364813902360d1413441d780b2006c0eb879d070a3e0c6ff80bb003e44941768053050e26c410f88190d8e0a3c2b49394850f449436482271c2a080c28b89511bd23e1c718873f0a8a22aa0ebc0bb1bfe006c02c801f05da014c0eb836f050e38544d88819224a1b1c147cfe50b1d0a1e3ce85d1199d075e86f80bb05da37fc00d879d00b2007c1c08f830216079c9a982d322260ad40b49299258244943648e1500ce416c7c381d7115509a603382b3084902ee00d879d00b202ec7b58269070a49dc9b3426980361e7405d8f6b00b2007c892826906de02a456280590d9234d4142c3d527a909a605d805900361e741348d83158a14c48b442698036016417887370f3a0e0439e801f1f06154c05d8f6b0e7644943648d35033647f49ea419ba72a0e3c5a140bb80b20bc416d87370e7a3f0c00d879d003e44946ff819b06fe0e143f28f83206a154c05d93950bce1b240338d3504d20f6a0cdc0591f86006c3ce8f2300b23f0c17882db251a1cdc39e873b00361e7400f83811f0605a4085855325320b4c15a8f130dc102a62e882868037016400f80dd01524b5c14782230436006c37d801f0ece0b5c887805905d21e94142916103363cb41034285811e0a14851419b8ece056c0cd431d924e239a174c0a925ae0a3c10d801b0df6007c28b8a4b0f610a3e00f80a9221e4b5c00d80590ece0b5c14782151e5a31f4290428f8a2e04bc7dd91f52166089a142c0950192035c9b484a4842b0b5c70a41e588324eac56740d3963a34a46398d0b186502a68e0801b00b2007c2eb80d303ca085436383df051e007c10a83df0bae04dc09786b5015210146dd870501a2086c6f28785123502a62eb83bd187a0ffc142862901524cb2147c5d703ca007c7e182f10176344c1ff828519ea4f3480342858de6128a10ac401029507963d381e504e5052e8e58d132529034e02c801b01a64804363812f0d6a0a12069c5d7003e145c3b180d31f76052c3648695252a04dc8e5822703cb1bec851414b85da4682069c2f11c561b2434a401b803e006c3b382d7221e4b5c02c80d3051e052c0f292790a423cb47d741e5803e016400d92d7221e034c0a5876702b70b5c2908f2d0d19052e16b8767051e145c0978fbb016636ea069c01b221e016400f815b00364b5c00f81e50ece0b5c02c8517132604bc1038fbb0296034c49b8c7e81a704bc88780d303e2032406d40d3a5ae443c113812f003e1d9c16b8059042a0d641af82e901a6036a174c2271fb20a347c74215862e0ac41be41e5803e006c887805902b60b5c059415b827200a40cd401b80b2007c00d80dd8f361fb200dd1c100361b1c0f28059003e04dc097815b01ba42346e6821505da367c4f242158d8e0374846851705e23dec1e08fe682b7006c36380590a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf145e592d70df21dac64c84010aaa177489c86fd1c324bd44728ca122b6298a0abc1570bcd097688e873082af0dc40ab420f84ba286a0abc15705ba04ac7e187a70c760b643b5844f041e432c6618b10889f055c16e87a70c7604ac16c801b12ca432c15f8cc285bb0b741b8c01b06071bc49dd42dd8bce006c0ab83c5026a3264378924b14162f0c6028c850aee0d1c5a2415785ba055c3b2837118e5083e840830282af055c2f383cd06e20b7416b820f091e3f0a107c3710ed618dc227820e82af1dac0ab448f98e605c494343718bce0b741b882d70a390dc63b583c902ad0b763b5893705ba123c2f382d906e24e9c00d8fc3079a0f144b2863721961bc40b8840111a210e41a0855520a216741ab8e18891f0b747e182d9126e1dac64c812f026e006c6e683c91bea199c3c2878913961da45d886c51bee0974247834d06ba0dac5df90ef0f6630ec37f8d0e891f303c3ee42dd926e1dac069820980360f142f340d381a60b743a08a87092a0e6c0ad88b70a521a94357855116a22cfc3a08783106a08243a4835120be123c46d455180361d0474c8b4f15362cf42c682a7172114a63a08783106a082445b8749169a2cec54c858d06a238845c7905f054e123e2ee848e892b006c3be85b3194a34343ec83a31d32268c714448f8dfa1a8429a82d505fa0bfc114866d02761f7c9ee857716f50e6e3a490870d0e22fc1cd919327890b76665820f994a2a1c86586a113ca44ca069c32f05ba125410785290e761cf40f28d0527922bfc3c18835041248cc069848f158a0d44487907520c2236c122815f0bba1bf42d587890db514a662c8c5f0abe28e2291c5c90b55125616e832f041e0b6c39e801b20fe4f240f284950e861f9224ad195116e125406982a70aa1125651c8c5f0aca31ba241c35111b50e6e59886ef16d50cbe16e832f041e0b7400d873d05b641fc24a42dd841e0b7416d85e7073625942ad420f841e120c107832f0803179c63990cb1fca1ae43b4420f825e083c2008482891f29946768a1f183d120e5c58b7f0abe281a200c20f0a4604e400d8cb9065f32940ad8a87091e44ca107c523041e0cbc2948b53279207943048457080246542b384831881159e4f78573157d120e2a882a710b622dc3a18d2f19c2120c69b4551984628942b28c2c8a53148c107832f080212560ad8a871ce21252200c5cb0a321e7429492d108021892294cc371e4e006c2e581370f3a0ef42fa8819046e2b72197d0cb0d721a844f285671411083e294820f03ca4f245a980d397a6034c58e8b0f157e2c14578874306a245aa069d23301a61d0c45b8827065e308c6758c26865f0b541a8858d13420bfa069c0d3186634a48ea872506a2058c419420f8a4614a409b8ec1003626a4543815b0e9215444be8c77188a334416a86af0eda22fc45e8831104e0cbc17e82450452083c20c8e7093532a1c0ad855112fa0d4462245518e921a1c3a089a90d5e2d4459f8a9d0b1a2e4a294c523003637d417845238ed214a4291855121fa04e474d804700361b044c745518ed214a46398523826e148a294cd7f0a5215440a88a3286632c1462f83311845154600d81370a521da4360817f0a3645642a84a338d82059451981650e922ac2294c7690a52332e00d8cb58792179a657c12b05ae086c0328f0b073a4942654c0cd23dd323e59785bd165514a637886370a51323637a831c990b3284374904314c51a0e34192dc990344bc2294c7da12e114a639c63723fa179a634c6f501b6024c1ea45518aa2263a4c6c4251319317649b8f7b0bcd113e37b844f0cc5310652591b883f341540fc45519f42034408491fb0895101e20391510aa129165228a07171615945ce4c1d953e2dc404d8b369827281427389f6923339c45978a9716d20d2c48c4c0fa7323eb406690f2980b2ff44ff444fa2761b1a209c2d91bed00667c693a10826113c00c4bfd8ade27e25f8c9ff0aee2dda382c7050dce33525a3cb4716952f965a2856f16952b865708be517412fb6636857d146d2fae67186eb1a652abe54b856f15212a865578347154108768df86c704392f96373916497a72f4c58785b915e12f4e2e385bb19a52f2e35c8d7095f322e48208e9094632be45184bc998da0d2458a4b0398ba0d245814bc78dd21b9459848f791ee2e5a562cc230abe2892120c24121ae35e24f4c9e90afa2b125dfcf590c552eae60d8ab51eca30725c1c6eb19812d5689784a496874efc2f34b278dd61b946094b1192ca1b1a583c2f10436292257cc57d0ac628b2570c6eb22c92b162b58b029563129c0ad8a870d0d2a0e984844a873724dc1cd4a8197ba026c66449e593ca2cd43778b6e9497292c2be85631419292e508856b17b129165df8b830ad627fa40cc12f026e18247ba831b01b6206251ec56b170928ee57c85bb0b8a2dd2519c0d916e22cdc6e18a9e884b425c2128fa08f5b1eb45e586e717e128a667c8b1093cb1ba43738b28935f13e49d049a784b637da4d0cd11027e29d2294c5290ccd254690887a29273490c40149319eb21132477c25907a923a61d18eac915749dc8be862a90331b4410747e59a5e346c2b28a828f5b1bbc3748ce68f4b118c1db91ec8eeb0b64713819d270d1d3687d804d270d1c9e22a83f90a0d1c4653185d922ce3282382cd2d0dd63362294cf550a51) (ReplayFast.packedGroup 6 0x9d608d937c81a7145c86d40aba37a4f84236401981a609d400c86af015604d49268ca08157055c357874d15be1bd43a088e5167e2b8454e8b511a162e4a04ccd570c050066069827501321dd409a80ab0dfa006496b8be51b8a287204cc0ab0dfa006406986f5210e23143d7801b25ae055c3a6827b05863f7c14c86fd2272177484388bf1062091436b8099194235d41b8427b8e9a1bf489c85dd21de1bd484388bf106222f40ab8295048a095436b809904f635d41b882a71b8a30348998f6506522ae433d8ab6854f421c46287af0dfa1b5c89c85dd1aea0dc438f84d902ae1dac24386c1267e1c4c6038b4684f7421c13d88be8157006406982a7268e4b5c0ab801b015620441618135065d02ae9a386f526ce372488280ab0256036c01a86d907220e5c746844c854f034c37a82a705330f540268298854f055c069801905b64d1c96b881105861d3484388bf1062006c122809301320cbc18d82bf06e2421c45f84691eca0a9c2a8ce9913d10a9e84388c50f5e3f7c37f82a70e462c4a234c37108d2121e74c8a3088d3421c46287af1fbe1bfc153872318d50dc684388bd1eba22fc3a0908b22662f245f692db157a1004586432f99421dac197863d1c46136a197d087118a1ebc7ef86ff14c50b6e069874d268e006437a9087117e006c9b38dc9008a09ec097831b026e41048be8c690db23e3422642bf8f020afc606427b95ee32845f28f65155d00660699087118a1ebc96b885f249a1d3400c86fd21de0d3413d82c31fbe0a346e28ccc851b315c2bb8a3684f7493437a8d7d0f3a006c9b38dc9052a0e0c02286d70daa079c0f7861d25064434226401981a6493413d82d1016a034c9a392d70ed6055c13d881105861bd46be85b3249a1d3442f9087117e20c43a08299048a006404c82db054e18f4711828c85b72bbc96d8c4a854f421c45f87491efe1bfc6248f6515d902663bf8b270dca243c9db401981a61bd49a392d704f62044926874d11ca217c84388bf0e923a6c00c863d0faa3e349d092f50d3e1cdc178837509bd00660ab90f705861dac36080992106006204cc6eb11321b643168da31c060264483427ba49a1d3437a879d25ae4d9c14a825524ee0dc405a427581a6055c13a827b026a49342ec427b803601f406981570ed609ec42f81651d323cfa13dc15716d6055c069874d0bb21bd403e874111ca17fc19786e716762a646858b8e84eb4b5c0ab8b6b04ea11a409a8487210e22f40ab82a704f62d32153cf5d0efe1c1437393b718620a9c16d44878e9a034a234c15704ea176216dcc310802349a13ac27502ae2daa13ac0d310be034c13a815705b6289c49e866d18610cbe56a8d0285b7034c0ab82750e9a17fc13dd2d9153109d637386e324961b8c472877f210e22fc418815718621d346388b1b20e9090e346868681a74b5c0ab876b0486034c350894f1a6a09ec3578a050aee2df413a8135065e0b6c522427b82ae034c12186a1129e1dac69a827b04ea04d41978f3f05b70b6409a863d0f3a174420c82631986104c717823708d22b7213dc15715a109d61fe86950165034e12180d3003609d409a8e9904f61d0484388bf05b61bb4243907313d1121e5b486c3152d0b6e00d8e99149509ee3a481570e821db445f827b05b60e6c7fd8a988737294c2b28cc485b7238466a8f670aa109ee5f18a130aca2f6a13ac0d304f6055c0ad9087117e09d44fc857d16ed09d65e1886f075e09d213dc0d302ae23da13ac76b0aee2962069c2430ed61e7400d8dff04ea04d4069427582ae056c16d82750af609ec5138b6e84f7055c2bd9087117e22640ad839b04f61e0c328439b8b86182213dc1570af6421c45f885d02b60e6c13d84870f070ebc304ca2716f9121e24384d9246915ee84388bf194a0e6c40e8a8b0aee278a13ac15702b62ca413a8b2a85b7055c16d8b3081a704bc06982d91f8604dc20c8ec104c6330c20989d1046e291a114c2291c450b6e3048dff02ae0b6c60d866d17a22bac89942db8c1237fc0ab82db0f0615ec336d0af06a219b23c1cdff0c120b6c0ab9133068e19b600d90af246a3b34513834d099213fc63887310176447216dc15715d644cc2bb89ec84eb421c45f83af0b8621ba121c1570ed605943368157048604d4738815b210e0e6c46287af05b60d2c54c8a97151e2a6c83c82750e46329a16dc9f10afa2cba121c66d0ed6006c09a8dff025e1064069813705b6036c1318cc30486362a336c1570ed60594336872597e215f45fe466d82ae056c84388c50f5e19b43c187df0e4a0ebc2bb89a314051c965b7872516d91f7e5bd872516f91e0e5cf8ba10e4b456c4a591a88cdb421c46088bf02ae056c3a08ca522662a2c653866d19e21a96547913d165119b65218a988c13055c0ad42c185820e0a2c6c091012a16b212ecef504b9081e45c851923c105260a482068ae703bc6c444698be611a46ba45679aee18aa2adc6fd2571154637791328a5324f47ac92348a3b1ce49c244959d964614840849487d31d9c1f440b783da175405b4495a2a20c52247c7410e92236a11ac23506090a36526828d0aba293a227c4430c4110061a8913e86e3033487542bf921e31120abc1571ba60b748b7812b0c7648a400d92d72096259417582bf27810b762f3801b219610e40ab801b079a0eec8df81390232)) (q (ReplayFast.packedGroup 6 0x3d7445f889908be08a4316873b0c86191431e864d152a08444f082f1121a29242b78afd0dfe2bea114c45f0156007c3bf88f100360b9c15686f3210e22f47ae88bf1102191c20082fd124e08a217ec7490ed627842f183710dfa1e4c28a87d5257e384c22b82b70b2e388c1948ac68453421c45e88271eba1d243b58b0d156e104c5648dc506a20b5483e86fd05fa08a4580440181561bcc3a48a9513c2178c37e87930db236c422b84010b2e1bfc1948acc88bf02ac4788a96855b11942e68ebf0aa202bc156873917f50ab681082ad04b2167a057c0af078e2602173c01b015623c400f87810de6421c45e8f5d117e22044608dff05ce117c1a583490a22156c31e85f706e2121c2be85151a8e28322fbc01b141e15945eb8d470aee2f322adc0ab210e007c3c082e711e2006c6ff845f06960d2428888bd1eba2cb44f0857d142a1bfc50b4511803623c45ef8bb705b247145ec8d47179e284222fc0ab0de6421c45e8f5d117e22044608a9708be18f454a8371090e14546a38a9288bf1e0445e8f5d117e220446080ab152a27842f186fd1c8a144439d8645149215bc22f8891154914464f086fd1c8a1bcc3b58371090e14346a38d1324b10b9e00d80ab11e2007c3b582e70a220d2c47892f68a2323c400d82e711e22aba243c9e10dfa0dc436c851108ae2a9416c888288bf1444548441384b609a4379830d1b6244ac37e80af22fe46aa1b8c9e10ab625d2186c25b1b5e4f847808ef4803f0dc400d801f08ea02ac64e82e788ca1bcc28c8d47078635d498281cb08bd007e1b880ab0de644cc372830d08262e6c00f848717da1e9c1734487a10e22f47ae8351227e2e4a00fc6470afa007a173c25b1b3a3c041a682e71de9104e89986e508250c3689986e50156121c2a88b9b0e1e44cc372830c8aa3096c6ce890311fd121e89986e5210e22fc8c98b3488eb433c2e0919a884b10942da85bb1629109669185c11619104e615857d14450dc647880aa85ff1464156d0b51c021bf492d4129a10e22fc4188dc5121e1bf41228f108157191c0948695055a1bd400c821106e21dfc83c87810c8e006c10d812901561d0c3a490871ee222fc45e8f5d05fe17fc47a841306363a6434692db1461104e3a18647015604a41b89087117e0ab400c82110efe1d247b888bd1eba0bfc3c08aaf25b6311a1b8c64700320ab410d8211025202ac20982430b1a2bdc4d6874906e2421c37a8f71117a3d7417f831b07561a32209c64715c10ab632381290d2a191c09480ab05590dc600c8211226641e433c42ad951e39c459493c70eb904a609486af01562b7a094c12901560ab400c82110dd6421c45f8899118e224c45e8f5d0e923564316821b20f2006c17f841325b224ac18d8371090e45046328a3509ce07647d24413a10e22f47ae8019043615444b7831b08010ab637580ab0032084484388bf113219441d788bd1eba1d246ac812905fe2a4496c82ac85ff1bd416c8daf04b61afa156ca2b0afa3142094c0ab0e92187400c82110dd6421c45f80ab20f21d246ac863100a63d2411382ef117a209c7ae885d0fe21cb45438fe31b1638bc0af834d21de1ecc09484c30f0a246c88980e715120bf417f82ad0376329c48c8d851a8910065898abb1616100456540ab88261a5400d841300321d04212821b044211d405583bd15f21e9c4c489ab122a342c4cc40ab88260064108847520f210943a48f71210e18b445f879d0e821bd43c588e50b6602ac2ff868d25b617dc621468da10e22f47ae862d0ed62acc5738ac306a237147f981290dfa17ac15b8e2315c917fe57692db189111d621284130dca217c660857714ad109600c84250ba2006c0298227040630f46ff91451e92104c108815b20f21e7484388bf113219441d18e9105de26346fb93a312ce079c0f786e10dfa498495a8ce2884b104c3a09087118210943c086a51f31109600c821102b63294121441388261abc3b58165003628142b5857717123a645be44138032084437585ff0e9e1db445f88990ca20e8c6ac862d00361e7423a82430d1a174442f8c3d00a63a4421293a305de3d2437084130dfa4ad4555468d8032084437585ff0e9e1db445f88990ca211d412183af1ab218b483c801b15161bd4472868d01570b6412d8e2701564c54018817c8d1b0064110821b08fe23d434687230692313a391c9e70ad62bca23fcafb0692315223ac3a300361e7400c85b308fe11d43c586f5230e30f46528053084a3a4417793a31bd91a368b988e68bff1bac00c82110f06090c391885f04421bd437582110e92421c6ac88bf117a22647ae8651075e1a3412d86bf0bfd1c8e1088baf0e923d4c1d183af0fbe3a4417787228fbf2eb41a58ab48f0700641088dbd181225f474887491e5d1dce7629027112d1c8e5508705a186104a361c457048a1b7a34ec021015514b61d7852c8d3301f489946958d5e2dba346c78117562fd233dcab906922fda336c66d194119e666b85c115d919b674c8a7a8c3b1bac702868685d31bac37282e88c13136475145ff844638322ecc5bf1a2909ee378827a8b1b16d4574457b8f3a3252134c64304d1032e28d80ca89cb37e43b9423f8e7a08fa234d2450d310cbe3b2867880471b9401142db836e4eba15fc03909c90a9e07c90a48533465c60142958b1a1a7213dc0e327cd) (ReplayFast.packedGroup 6 0x23860e7929287a31d543c083510f222fcc46f4295a2f63fa431b902104c60f4414a48378b3e478231dc92d106d176e2ed896b1efa16a206bc0d70c75142635e801a81af025406480d7127a25ac92883c50a1118ee37c82230c76199c1e2801a918f4a3c643438582ca0e1212ed23501773b34264801b017613fc12e48938b4a4bd2448c38b08ee3cec90d809e8db337348a645898ff240a43fd903d022a354c0b385350a23162c2fd43199d96098c16f929706321b6418f858921850fa61ac82df07d2144218cc63d0eca3aec16f929706b20c7c5ff873f1ec60c6224ac359063e125242dd0c92285162631b831f25ae1ac42c447318baa07b43988ed3034d20d6865858f00ae1bc410f8c7b0639207611181568c431dbc7c0862085f3207450e8c1f0ae230b2150cdb905f237620a7c14f132205320fac2a103e920a608c8f551fe912b63c284ac8f53154c2aa851f1fad12a604780950951179e80b87dc8bb336642c88d68861b0c3426d45cf8a7e2372200c6e512a109ee13d81fa86b717648a342fd9796006a13dc5cf0de6119417e8d6117721ce430b835a8147028c13d8fb4809f0f142f3863722aa1bdc76480a31c3203442798401094a013c3d4482787fa1d8c684481990321c9240eca1d144920662f885c91c3d20462a085491f751fa6340901081db03b49e74235a10208d464547e59ae627d23efc4b108e2235a3eac5471dd112fe81988490a7a12fc98b88fa8f6700f40378e4901e23a5a0a9c15102a600740668fa08f4b15644fd47838f323daa3b0c9e30b8a27e23aec0cd05991d6e02d80611b251d5e46690e88bff1cd42ff474fa2b21132396cedd097e3b8a391c07d21dd18e6029821f0c721ac2388c51f0a86060c38890fd16491c467f78fa119011c3e32e81168a3b1ccc28e46d9a10249ec19f46398e7218e40a4c767125a052401a46058b9a328a171c76705c50f1e27c85d31d1e4fa41e386048d7f17445df46b387923ab2352d3091ae90eb63b083ac8d3f2ea43748b36860b18dc18246958c6e42d2346c1fd19150db631e840906d919ee54f834916a519e63a18c3e8cdb0d6424ac4950eca2b622decb9d0b7a2dfa2dac5b516ee16dc5c645b58b6a4892318d39102b5187616b8117026204ac885927089eb1b943768b3488cf18f493080e526ca1a7a230c9f7075e27e2171c2e325490e8623383b907410f1e37980d108c213d46f240ad878e02b44c0460987fe02b47b489808bff1ce439e88288bef1acc32545bf8e861b942df45ed8dfe34f22dfc7570dfe16fa2ecd05d0c9516fe2f290dc875716fc1d5458d93c616ec4fe43ab8bb216341d544d191e61b7c2688ef68b5b0edc094455b9d4a19ca134c3b704d2118c144825516a90a5e049808f052d0bde54182f68aa31bd41ce87d48a531cf4658451186b2439226bc6470c9e194431786e517d5126e06d90b4890f04d400f445f84b2255a1adc6f31f621b643f480a7222d0ab626b86d8851b427c36741fb85fa1ce415641298de6176c953925108c6460a055c01f0c8e04a4478924d01560062094c1290d5e1dac323828c8253007c094801903f60ba61778e1083f7007c09a876b025200640fd82210436084400d82e920f2136c531849b191907ee0948019003e191c0fd80ab885a37fc61e80530176006c055835b0a5110b60f6879d05de259a0fdc647003e04a400c815b042241e409a8647003e1dac00c938b0036136c97b8a63210e0ff43b188bf2482147c65d875b17ca02ec802814d1cb61552094c01f0ed6176c09480b1026a0bec7ce842d03f6136a216c09103363722209c463076e190c8f641fb803604ac09881fb01b61e948c14129803e006c09482e78f3a07b44dd4129803e04d43b59087118a1ebc4508647003610b465092f702521b0453187110c5e46a425083a30c1104a63b5801f09b6421c45f801b0c7a126c1fe876311a21cfc28f812917ca02ec0a682e70aa91006379846109964cba1efc3f707bd0dc67ab817e851f0dc41478e0a86e306cc0db8e3483f71bec2ed81fb05de3d42186c3f908990bf6232923e85cf1bcc30090711ebd0ab62ed8465216a35840ba8bb9120905be3798465216a05bc9308ec882530d1c3ad8129182d05be2ed846502de16b2055d1a504c62eca00fc0ab0ed6191c00f86af11e20a360b2866d003508a641f8fc4803f421c45e8f5d117e2264055801f0efe23c400d82e7055a08a41a4830d05fa18b439d86430c8a18f4326821105e2243452489a7051a2d244f0856f0dfe11fa17ec30d003e08a41a480ab11e2006c17382ad0de6421c45e8f5d117e22043b586470802249c17e8bed082627841b886fd0afa145470982b71c4628b2209c6f3124e0bf41a4877f0ed6104c37e8e13056e388c62d8565145d104e84388c50f5e44e4305871e88030c3400f8229069202ac478801b05ce0ab484388bd1eba25bc17e8bed1692278437f857d14690c3600f8229069202ac478801b05ce0ab4186873b134e2d2a186c01f04520d24055877f11e2006c17382ad081a1e043799087117e2204237876b0c8e0c3449382fd18c231b433d899d1336100437e87d51c26115c15b8e2322da2c0a200d087118a1ebc87791390e3e46ac1aa81bd0bda0ca607d8f90861b23c44b78b4b05fb0b6418642298156007c3bf88f100360b9c1569087117a))) (q (q (ReplayFast.packedGroup 6 0x12d403a80e71d26043c3da87bb0f7e221c3fe886b09d213bc2378f8d0b1617bc29a870726123b9c3f385a7258a054e0c38e62821f3a4c01c807526c101a60218ee1096a01d4081886710ca41a442b87c300d23b54080810b020e37647498d8100724d82034c07500863b8415182a5053e3b647738ed1021e376423984ed1d6e07fc0348edb00ae1b3c0a98d8080d33984240858b0b2206140348e6282a70344064838f087600d42028fcd0d124952087ced100ea010c77080fd01fe36040878ee526ba4c7c4398eb705120732087cee700863b846d993391db5040e03a80431dc2039c274847308e2376476d81011daa0a94081410980863b8477184b50016376407e810101fe3b540388d811d26010c770807501ce0574001c05b10ce218c83483e5000601ba038c07500863b8418993371dce3b94340933e8017010c7708ee3096a01d407380870016389402e81bb112a1f5c431883d09d211bc2398edf1f1a162c29c85ee8017010c7708ee3096a01d407380d1019e03240058e93020a4d2c6c08ed5007201c46df87bf08f221ac76d831302074cdc7738db31dc9031e6c0803900863b8425a807508e636fa005c08700863b8477184b503aa040c29a8109107e0f9400580c71dbe11cc22d40c780b6360402180c72612110426f81531dca3e9c03e89d4821301d40218ee101ce1ed443184e908f211cc76d8edf018e10ec6c0803926bd040e77181b1010e010c77084b500ea039c0818895242a218c2c584e908de11cc084410383aa010c26f894480eb010c77080d1081a10c42118417085e360476d8edd1dca041c07e8105071e36cc76a8dd91d2605ac77387190c2214d415280751dc6040c0d888dd021e150c02e8e2480eb010c77084311b02041c76a84171dba10bc77284231db636cc77382a5096e10340828e930c2203f46ec80870e32039c06680751c4a01740ac81ad045a409423981db897a3b7a081c0431dc2108c76d84311b02012c20b8edd071e0414083810306f9043e0218ee1096a021c073822d242a11bc239858b02133e3476f4103819a033c064912b125a0d9a07bc3910dae0f64768865d1df63ada021c103021237646c08255069e076c77381091b02010c2158435083e3b6c7728db31db9010e3db87c30f6a41bc0ed8ee7021236040818dd900720434749810f1daa039c07b80c1036206bc0d581ad1dc63b647318e2500861c2499a812125860c9c76880a11dbe07dc23b8eb706f63b6a07bc3b701ed12f60c281871cc6046c4d2449ba252398a203d09904d60f4636b8ed0876f1ef441281db1dce040c6ec810f1daa1b5c4848ed081ef1edc3e181091b02040c6ec810f1daa3b7c07b8edd076e10dc76d84770fa61ca4276826704d6191c75b91ad1da10ede76f80f7076e3b7207bc7b51092076c77381091b02016c0818dd9010e0434749810f1daa12e4964932101ee14dc3358ed906ae3b8a1dbc7bb0ffa09540848d81021a3a4c1db860708290ede0ed8ee7021204341db8e930fca2d6c2a3860d1dc50ede80887e916b21a3c3bc93ca866f391c73142c7804e389212ac1091b0204340ae8e9283b7095476d810f1daa0a940848d8100b6040c6ec8039010e043474980e708564d843da81db1dc6130c0d8889483b7039c08481031bb2043474982551db6360401c842b26c21eec3fe815d058e398c0c381ab03b50b1e3db87c30f6a095476d810f1daa0a940848d8100b6040c6ec8039010e043474980e7058e03dc44a8ed9035a389409080a108ee3b7c2d292c30306061419b833b1da10286050809f04d606148158ed0858f033406780c9098212f476e8edf1386169489a8fd684ab043c76a82a50212360402d81031bb200e4043810d1d26039c12a8edd0982107c9b087b50f7a03dc44a88251db206c40d581ad1dc6398c712837b1d6e09dc163437b824203241d392890ece0c2c139c8111e150956992843701a20e3c7e6810f1daa0a940848d810206376401c8087021a3a4c0ae825500ea389413984bd1dbe12247c085f10a0109ce0d680e7201909560848d81021a3a4c0ae8535021e3b54152805b0206376404380e7019a3b8c30684c30362409490a8185030e162c2038e6283373ddc43941738e861b9445b40ad8422432a052cbc3015a02920b7c465014502b60569155003502b60b780a5833616cc2da8ebf193a029413381fb02e602b41f992d682df32742da80a504ce07ec0b7876b08ca028c5a1419b82de02ac6148c9d0b6a029413381fb04e6095464e85b5014a099c0fd819a84ab32742da81fb07a215d20cdc6fd02e602b424d416f8b7a2f0c4ae8c9c815b02b430440a5993a2f0c3028c8f01ae05bc0528cff18420c7c08b82110e920dec7a983a30251029664e816f1786323c05886fb0b6611940b9898112d63afc12a84cb1c12176c8108ec9014a096402b88fc82df2f0c6478c9d0b6623dc232896b1d7e095426580b1130205cc37d8e090bb6408412c80a500ae149c1db801a814b1bec23293b312d602c47a880a503363df40b745db8e761ccc32286d51e16255a12ac0b1130205cc23286fb216a4d1c36e87390e761ccc12a93050bb63c2c9b348f7993a2f0c64780d70c0a33fc0558c208aeb15d462943f387e607fc9c846058c0a323a479c3250d6d18165e186050b69149e2cf925f006905ce0b985272609) (ReplayFast.packedGroup 6 0x1a146ef8edd0a8e009a034c0171db603b406480d10006033c0348e9320323b540048d8100ea010c77092cd21321ed43df826b107e21ac76888051dce1b5c99d8ede802f03b406480d10006033c0348e9320323b540048d8100ea010c770810f259a42643df826704ee09ac4358eb71da2201402b8f491dce197436b8017028312c476f410f81da03240688003019e01a47499019001236040218ee1019a1a1401381190a92151c2a08f551fea043c76e40ed8192034400180cf00d23a4c80c8ed500123604043805b0bba01d40218ee101ce350c237847308f611f423c8edf1db60e443b788931cc603b477384b7054a1c640a092cd0f6a215444a870d036a1d4483082790316234a0a0c0091b02032434280550282046406d40ed88de000c0218ee108e63b7c23c8edb0722224c731859d0192034406780691d26406476a80091b021b5c3668ed1053e09ac076824d20de0afa0a0c0cd0192015408c814e81db0cb41b98ed880d300246c08039000601d40218ee10c224d840ae87b70f761efc3e187fd10d6357473180691db60504237847301d9050603a80431dc2039c066809f09d212c40ed40698012360401c807526c21efc43587b70f86010c77086110006033424087df03b50026001807500863b8407380cd01fa04146ec8e930c2201a476d8479001206140c38e63097a4e6476f858b096208a4730400981fa37640218ee100d23b6c23c80091dba04147498611020e3b54001807501ce12043e387cb0ffa21ac27484f121f2030c38e8ee711b23b940ac84410fd2151c712406980123b740838ed5000601d40218ee101a20e3c21d816b0b9e01a4772400981fa37640828e930006010c77080e70192050476d804b001211bc2398edf072216843b788930b16398c0c381ab03ee059c089811502fe38942a4934083ef184488a87f703bd00260218ee109660414749800300ea03346a0886710ca413442b87c3014e00241f685350a760b1a053c0fd1bb2041474980e7019a027c0538185031b061c2c58183a732398a0a0c1051d2603f46ec807500863b840738479008235044338865209a21143e192cb0ce6027c712852b030a3d2a087ced51d6e08b484f84ec81ef398c076c9971dbd029e07380cd013e404c0ed409d8a6a4b22037c0ff1d26040476a80fd1b02010c7708edd0966018403a80e7007a1f24037866b0f6a1efc834883f10d6027438c8ee706ae3b640d7934326760284768409d80863b8442490150a6a03fc74981011daa12cc030807501ce13ac2778edf0c0e46ec731808903563af49e781f680d31c745b0400380863b84771860b0005005e03a80431dc2039c77286cf0e3a3c92001cee300d23b740018dd9002e3a4c082800f018e3b7a007c1051b0200e400780431dc212d403a8dbf02163b540828d81010e01840218ee1096a01d407380d1019a032423784790dae1b4c76d8ed10722277414f809d102a414c8569069214e275c11681b71c4a015c7318121029d0276135829f00c2092c77d81f31d6e47ac0e680ed036e06ec73181211c49005e007808700c2010c77084b500ea039c0d8809d054e0f9482790a710c6005c82984e91b0211bc2398479020e3b7c76d8ed500961c74772844701ed027600780431dc212d403a809d1b02041c76a82a3053e3b6476880a710ce219482688570dae3b7c1c6847325923cec22c853d1cc6162c712833b0305029e03a80431dc2039c274847301431b5c76f409d8362003c37e80431dc212d403a80e701a2350c01c80170f8a219c44484e908de11cc23d847d08f23b7c76d89dd0dae162c76882a90bde1d4c46d8271031a027200bc03900ea41a49b0400f9dce003c76a810702163a4c030807500863b8400b870711aa219c3858075019a41346e892ab0a6a0b1a00bcd8100723a4c04380431dc201d41f287b526c1003e043806100863b8425a807501ce034406682a50e320c4c153886710ca218c74990690f8622547a78f0d020a08b40dd8ed91cc636040638e2500723b7c09080a108de11e40a692891db60c446aa8fbb23d5000e0348edd00c23b8c03a80431dc2040407f8ed51d26000c76f808d001e3b9c1528719054d003e76f80ff1d26040476a80fd1b0201840218ee11dc612d403a80e7021e3b6c007846f014e127c274814110ca0a8c14f88571db23b4495180171cc5043e25a803d08e236fa007cedf01fe3a4c0d881011daa03f46c080431dc2043c768829f001e1eaa087c0511dbe040476a80fd1b0201d40218ee10192043c116828903fe25547a4865d1dca1c745b083bb00c908b66c0933d1d6d043e0218ee10f6a212400790d0800703fc74981b102023b5403080431dc212d403a80e700061efc834886b279e0c4c0fb400381fe3a4c0d881011daa01840218ee1096a01d4073800306263b9c36b8ed1279e08b4826810e845b03fc74980fd1b0201d40049360821f01d40218ee102023b541898ee701fa3604461800f8cd64cfa001c0ff1d2603f46c0806100863b8425a807501ce219c431904d045a0f940018f0d001e21cc73183ed021314d494440699dc604240348edf021e3764116c1010459043e771810900d23b7c0878d81020e08b676a82a5053e07de1e88ee6821f010c77084b503ee3b54085810e83ef01d40388867039b41a4367410f80d23b7c06080431dc2)) (q (ReplayFast.packedGroup 6 0x3b8c07f8e930c1e03f40738e2510e64ec43fd906900a1000600180750012029c74980ed00023b6c0038d81018600f495b800919ee005c6ec80a7009a000c0008edb000e030c0378075008636043d987b5107e3b84064858b1cc23b7c1cb9144802f000476d80750086029c00380c31b021ecc3da883f002e3a4c0018ee1019a061c25e8e631dbe049c0be858b1cc1001e00b80a71d26000c06680fd1bb2001c0008edb00863b8407e8dd9002e000c00480a71d2603b424087c1222a00948a993d919ee38947fc8e62804b041c053837c802f000476d80030012029c74980ed00863b840738185002e03f46ec84810f8e1ff430881de802f06140008edb000600240538e9301da01d46c080c3007a4ada003c187059a398a000c06b1b0203f46ec81071daa000c00480a71d2603b403a80431dc2039c0668611004a06140c384bd1cc63b7c00b92c7096215cc193833d0002001c1248ed0804b00940358d8101fa37640018009014e3a4c07680431dc223643ff886b00ae00fc1c783911dba3b7c2398d4080af010c7708025014e3a4c001800901da23643fc87c30c2201ac6c080fd1bb2041c76a80e707c6027c02b847307223b7a076c1af035a3b648a98e24807f03f46ec80030e6e1cf4064803f1d6e04749354025814e3a4c00480030e761cdc0668159004a3892035c0a71d260024001873700863b8406880cd00d6016c06180ed1c4a06b430881551dba0e3c0b584390ef201443da87bb0f7e1ff44358f0302063b7c25e8dd9021e124c1008019140d040e0218ee101ce023425881031129055629d87b8821f000c08e91f881db000c00480cd02460b5c0aa40c3814e0024001873b0e6e03340128872814f0024001873b0e6e03340828d81014e030c76d80c901a2033c80c8ed5019a20ec6ec81051b02000c39b873d00ea010c77092cd0f6a41bc07684731dbe0e4408e8055006a3fd41058eb71df63b4202bc003019e0324133827704d63adc768820100ae44ac13240ed80ea4b343db87c30006033c84c84ed04ce09ac75b8ed104020b6413240c38192034406790191daa033441d8dd9020a360400187370e7a01d40218ee101ce11e4061909904ce09dc75b811d00a63fd483383870c8e3ac2061c0cd020a360400480030e761cdc053c0250d0901a60768684802f000c39d87370e7a033c133826b021d002600180431dc214d400b8edb00d2029c6c08e490f6a1eec3df8849206620fc3fe886b202a3b742a38e250012354c76c8e630372049c0618e931f5a162c2d28e611dbd030e3088f030fbe06148948ede814f01a400b8edb0a6a000c03a80431dc2039c066810701fa04140538ed51bb23a4c76e808708f2151c712861100ba06b44038ee701861f143e3903d0ffa354c9d88e63030a0b32061c0030e6e010c7708481017206140c3826b1cc63b446ca8f1a80d301a40828e93014e3b742a381591c49029e00b8edb01fa376402080431dc211e429a90151096215c3e180a680d314d400b8edb00863b846c0804b1dba00f41c4841a8097151c34240178a6a010c7708017018a030c25b84b309623b9c76e8edf1b66151c712804b0312360434280688313041c082837c80d33b94001873b0e6e1cf403a80431dc2039c06880cd019e03246c080691d2620ec80c8dd91daa00e438e869110460454133826b1cc6043e1068ed080d336040218ee10c2201443da87bb20661ff44658d531e06044c4c58e6280a3360403a90ba8097010c770801709663b742a38e2501ce012c6c0868500a20024749903d0c221fec6da4017802e000c0258d8100d205743428e9306163e0a025c0030e6e1cf4064804b021e154c1c7912b125a4022087c0030e6e1cf418581230a8e4902034c0170a6a000c0218ee11b02014474980691c4a0c2c2a38edd0f421ff408781ab1cc60ce4804410f8c22039c0f0406980a23a4c03a80091f8e1eec85d400980a23a4c0d6853500ea010c77080e71196001400440518a6a000c03a80d1019a033c41d8dd9259a1ed481980511c4a354c73181e927b10146001830b02460e9a00bc00301a2033c0648ed9002e37640288e93020a406476a82a300d206d40dc8e631c4a03b610982df02d101a66c08039010e01d407390cc80a33b640ea80511b02041c1be4051835e005c6ec807500863b84073803b8072002200bc0431dc203f407f8d811d2606bc52d40098c2205748709360800701d40218ee101ce000c0048d81002e376407f8e930c2205740768069007601449b088ed1db101a625b84b309623b9c76e8edf0a7e15144dc405181da005c6ec80691db601440048d8101fe3a4c0ae80431dc218440808ed5000601d4073803b26c24c8c3df87190e3a21ac7738ee509d20d5c23790450cfd00ee076853500d23b6c00b8dd901fe3a4c0048d810006010c77080c9000a00ec75b810f1dba1ee471285490a8220a2087c0ed0a6a005c6ec80ff1d2600246c0800300ea039c2a38e25035a1a42076c0171bb200246c080ff1d26057403a90bb00863b8400b8dd90012360407f8e9302ba184400180e70f761ff4076936b1db103b60688cf7031217243ce862a80e301f405540698012360400b8dd901fe3a4c0ae80431dc218440808ed5000601d403787b30f761efc3fe886b00e2030c20a40178012360400180431dc2033400b8edb00d2) (q (ReplayFast.packedGroup 6 0x14ac0008e2501421074772841f04a23602050c53b071a002478492c920763b8c427858b099218047e381cb0103354c731406b801e345c03540758a7601be77592cc80d7002476d87b11d22145c1658fad20723b8c7318e250a723f2495840519e1e3b742088b590a7614dc7128ee3039e26da007c7850a5600040078e9300a2400c1e184891b023b7c0358b571db901ae0048001083e0e347848f971dc501462eb80091db64a9c3d88e910e6a1ce439e8517023e17fc0a88e2500a2015c6c08047089210fc36c8ee50ef23b7434d853b00d329b4030ca6b14e1015e206846f0a5600f49b087b50f6e40cc42183b30026232c29c85fb1dc5014600492b315a63b7409e9318801f003c6a380091d2a0b2c01fd1e51dc5003e2eb8009001e122476f87cf0a5e16a47718fad1cc616445398a410af2158453a80dd14cd003e3c2914f098a08547e840098036002474980511b021a147c181190382003c770800100d213dc030803f012206641b1817a807f015c76a80091d2601446c086850382003c770806909ee00040308f171da20a7c30c8ee30c0e40e429a8f83007e3764074805b1cc64a6416d8edf073e26ba030c00f1dc2002474980690c323b8c27c860700ae3b540288d810d0a40e429a8f830232070401f8dd901d2016c76c8f6d116a25e4151806080d3002474980511b021a140e08f83023249d40048e9300a236040008685038207c40cc8e630346061481c8f830ece00fc6ec803901d2003c770835f06160dcc81f91211dbe3e14771829911223b6c24b90fd0cbe045a030c0690a463e3473182db1dbd015e0048e9300a236043428f83023207041b7927480a3002484b8e92807f002474981a1001e3b840048e93000200fc0f8927709f2006a01fd1051b02016c0078ee11d123b6c0048e93035206fc0e281c31cc63b8c76c8089034a49dc76a846f091a03cc1518edf071612ec8788f3a801f003c882800f00123a4c81a81a124ee000402881c11e85003e01f800f00a31a146c0400f801e3b6c025c0011dd900fe0048e932072002474981c11eee0b8c0048e93038200fc1b782d71ed9010e1c9839524e500fe0078edb1bb2002474980011daa3bb46c0803900860614342843120723e0c028804b1dca4be438e807d007e2d8a028c535073e0e3c76f88131db9012e0048e93008600040078edb1dda360434290391f061d9c29a8055023210c40c28dd90072012c21c8edd10263b7c04a863b125a014439c85170e1e460c72c932b1e9212442684051812a01540bf404b809604d47b4404b9daa376432e86591d6e0a6c74e4043801e3b6c76a80430e321c747738ee500023bb46c080091d261a140e081f120723e0c02a8f9f075a145c16b9273065e233496b8d7d0caa1b02021cdd90002003c76d8eed1b0200e40048e9300863b9400d840d08721a140e081f120723e0c02a8f9f0c0e1e7453091c30a2e1d9c46683c30c424b5c8338edf04ce15ca021c001001e3b6c7768d8126de1a846ec8d81007200fe6c084d900123a4c342845318163b8c0259038801f0004007840d084e005e0408d80801f376423c83a309b200247498003001e00fc1b78016807f360401f8267051a02e201fc0091d260dbc76c800b1b02016c0778087000200fc0c284810f8220fc16990c9053a0abc44a8f4f037206d4771933b1c4a398c76f81211c0e084a01fc0091d260dbc76c800b1b02016c23c80ef010e000401f886510c6215c169829d112a3d3c0dc81b51dc64cec7128e6325863b7a01fc8d70c0e431a00bced90122024c04a91b71cc63b44252832d1331003e0018d811daa37640e684790f8a216443388bb21f209ac7738ed10dae4d2476f4003808e000a005c4b7096a3b9c6b38ee2801300040ae80078bd23602001cfa1000303340018009000e376407e800b000e376407e8d8100023b8c0048e930362010c770860f00ea039c87090ba80170b5c0cd400780023b8c0048e9300863b8430784b500ea039c00584e910d21ff46a880091d26001c0668185030e060a005c0431dc211e476d800700863b84068846f08e6277476f4009800e000477180031f5a398c0db82ed019a033c068883b1bb2021c0828d810072042c76a80431dc2000477184b500ea3adc367865b04ee1edc152829f0f863b9c7688e4b0141001e00080030e7a010c770858b000e002473185ab0f1217340058dd9030e3a4c0858ed5001e014c02a8eb705363b6c13b84791651003e001858b000e00240008f27030a1cec39b852080170004001873d0b1600242d880c9009a11ac8a240098006001c0c2875c800f010c77080011dc6182c0048e93020a001c6ec80011dc6005c060800b018e3b740078ede802f010c770807500023b8c25a80071bb2002474981051b02005c00185ef0a6a00fc7128123224d005e0e688888013010c77080011dc612d400180e7019a183c0d880171db20024712803f0bde20f43ff815903b900fe00085391dc5009623c921d0901005e0008ee300863b840038dd91aa2000477181b100863b843078087096a01d407387f70ffe21ac274878d08e63b9c76f86d70552002c44a80611db9001e0218ee100023b8c25a800301ce033407e810101fe360476a8e9300b6183c0d8800700123b641518d510fee221c78685ef0212398a004c123205d001e0218ee10002) (ReplayFast.packedGroup 6 0x15406e840d1b02001407e80f31bb103f607c8009000202d407bc46f09263b7c258802509d100166c08ee11d2600ec771800d1db603742068009030a03dc6ec819d1cc606ac46c80050b12389207bc0f9001200e496687b70f761f0c3fe809f1e7a357423780f6800b06146c0803b1dc63b8406e840d0012067473181ab11b21fec3fc87fd20d240a49b0800502ce162c7e98edd0f42010e29a80c680773b84000803b030a03f471288a91b02010c74981b107d5010e02580fd1c4a046401d8ee10c1617740068edb00aa00240cc81a31f06070481c8e631d52240416b8117008631fc4058a7307ba0dcc2c884911dbd03f601d81851dc212d430580dd081a00240dd8539020e360407e903301fe050c749800520d5041e29c813b1dc2182c2ee800d1db60374004810680773b8425a860b0bba003476d805501ba012c004803b1d263e7c712853901fe03f46c081078876155453440fd881a002407e40ff8a7206ec0049033110e4f6c2f78e630b163eb207ec0f50f6a42e201dcee10c1617740068edb00aa0374206804b001203e401d8e250a7229a40b885551cc610ec07f93da81e7012c004817102a627aa01dc1b11dc203e425a860b001a3b6c06e840d000222a46c080f309d211bc40b803b1bb103ce07c8009004b3934433400d9dc20374206800900020424771860b096a03cc749800d1c4a22a46c08e49269a1efc0c2886b0202235a006c1b101f212d430580090a7203f42f7858b001a398c08a93db208e1f8c0c2886b020213a2006c00902360094080817d09d20724433800d1db240f41aa8144804b06140ce80251bb103f607c8009111620f443487ff09d2041c9d840f3800203f40848ee31dc203cc71285390c160e8c06e840d009600249ed81030fc63f1c76e887d0f76161c7248d81088229a477292230b1e3002079c001038222a4079410982123a4c84b800102123a4c0e28ee101e7360407981f08243151c301410f80063602084cee10c2200244ff4107830a0402082cd8100123932081cfc920290406000846f08f202d46ec40ff9b0200249ad40f3801206140d080f281fb398c0cc88b081e734ec6ec40e78d9234d477240dd8096470406e80e681db18347a2936081cf012c52f40d39f3e3892061c009093212246ec80a71dbd030681692c88173397402a826d071e45147bd82f0810714d429c816b09a63b8a028c0831b01012e007801a807f00243d081551f8e3a4c6a98fad1cc5003e0078ee10a56103401f804b01723b6c74880c31dba031c02880c11bb1030e00484411b0239243df886b01861f7c76f93091f1a1a042378ee7096e235a060c0b91d223b6c025803f081a003c770852b0012030476e84411b0239243dd887b0b02030e308860b1d263b8c2698faa818302e476d840d001e3b84295800907c24054226884f10f61604308860b1d263b8c0e281a11add02e6025803f081a003c770852b00120f0c1dc84470872360476e80691bb249dc7498611018e29a2034c009259a1eec3df87fd10d601a429b853b1dc6389481c8e930c2235746a08e6308e6224c76f406980124b343dd887b0f6a40cc05385811dbe18443058e931dc640e444980811c49012e01f840d001e3b842958009000214d46a3804b1dba01a4099812d242e09441dc8d810f423f1c43d85810c22182c7498ee324ee07140cc8dd91cc6029c6a98edf1c4a02540618125029d01a6007803f00963b746a38535081a3b842958009000202d46ec80511db6111c6c087a110f61604308860b1d263b8c0e281f080a3405402084790ab5012e6a3840d1dc214ac0048001088210e46c08edb1d22485c01e8e491f1a02d43db8edf1bd6210c05c403f9dca003c770800900a203041e4804b01a610ec01f806907f6039c308860b1d26494c77140e794ee29f43578a7a80d33b940048803127201a40708ee3004e14e4712403f9f4e00fc49c86a481a7003c77080091dba031c5278a6909ce29ba063c5370a763b8c5af8e248097003c02880c10792012c8e992f902ca3b92025c00f00a2012c06040c388da4bd40708d5f1eee1552060cee100123b6c22a8e9108963e3476f847114a218443058e931dc6071426985fd242e35ba028cd471d2a00fa007c001001e014476d80c11dbe0e2c06182470a063b8c76e852b0012104429b8f0916b2034c74940c380a2030476f80c31d2200fa061c40d1db60e2c29580090a6a1f642708dd9008211dc1d98841108e21243df92c9259a3b7421f8d808183003c050c00100d500fe00485fb007d01e69a08ee280a3003c000805100d71314283405180a211146c0840d001e00048ff8edd0a563b7c0358ee30992141a035c38d001214dc78480a71d26015e93b8dd880a31404007c00f00a23b7468b84c70196175c0008edb0f623a4439a87390e7a145c3bb8ad30fc2102c9b18d8122aa3b94234894f00ae3f4c03c8ee3116a01aa02bc7350eee145c71290a10142015c74940b987160eca050c2cb1dc601ae69280ab18710146065846f0a5600240358e9301423b6c3d88e9108220e2428b8f0900a23b8c27985fd035207440e581cf062a398c71281150a76050c3ed87e3108621f41d880ab0b0902860358e930a56002424c84891bb23b7c1c680a12006360420f80a71e1214d44708ee2814f107c03740a189123b7c0358e9308de))))) (q (q (q (ReplayFast.packedGroup 6 0x10c421a80739dc23b9426388dc80d70414433405b801a001430380090202392486288d680af400c6c0404b88de124c0a084e8808306cc01c80e9001210cc02b92cd08de11cc3da87bf1dbe4454435891d0b1627749e184af1dce1c54277403ba0063b8200ace630082001430380090856015c69d8851259a11bc7708edf0f7613143fe8d5d1d2618647c190390ece355494c8f8d0a99003670880058012000406e840d000a003476d803b002a0614025846f091a376402080571b0210fc4548edd1c4a14ec02d809f0f8a1f0481e84bf1aa60cdc771405b81ba0014004840d002a0614025846f007612346ec800d1db6010402b8d81087e3b7400088a91c4a14ec05f80eb1b963a4c42781991f8e020202bd2cd01d22082025c005014200ea00ac03b000a000400a848d01690056000800701ba001400a840d1bb2002496687b70f8600ec262800100ae003476d80dd000a10f476e8389081a002496687b510924ac401d84c50002141c0298ee301ba103400492cd0f6e1f0c3da80e900b6003476d8041010e00ec00284d9009602946a1846f2132027c75882670696191c376938b044e44a40f98fe31cc61e7c0c381610c262d2a00ac0dd1bb2001401d84c5002a01ac00e802f01ba1034004800d000a00ec26280010a0e11bc84c82670b1e089a00acee5002a3762035c40d1bb2002496687b70f86000402bceb70a0e11bc84c84ed04ce09bc76a90c91099005606e840d00124b343db880101d2003476d8041009604e40298eb713c6192410c821701360054758403b801a3b6c000803b1152360401e80dd081a00fc0358dd9000200ec4548d81001a3b6c76f838b0f6a1eec41f87fd00ae073c0e081c71dc63a4c73192c51e76061423780b480af01ac6ec804b007601cc02b8001000a00ec454800d01ba1144263806b1bb2360476d818503423a4c9a681211dc501ce0268f9e80d7015c7728001009600ec454800d01ba360476d8edf07161034004885101d211dc0c28eb10c923c7c75b4057800200ec4548d81001a3b6c76f838b000a03742068009087a3b7425c80571bb24b3423b806f0f6a14d429b883f1dc6116426481cf1389015e76f80dd000a10f476e84b9001a3b6c000803b1152360401e805b011a10340478057030a06840ce8e931cc603c49b0934d03561ed477188950992073c14e80e480af01340258f9f00773b7c0068edb000a037420680090002389402b843d08923b746c0853b007a00ec03792c91bb2213c42980b51f8e1efc2378d5326c240ec7318e930b1606fc76140579dbe003476d80dd081a3b9402b804d008e014c6ec8d811d6e192439440579c4a001406e804b00ae14d429c853b1dc63b74264843f00d63a6c26d8fa7081501ae6c08edf001a3b6c002804b001206144288dd909c2067426d8fd523ba1de202bce251dbe003476d800501ba10340048057087e3b74964884b109e1f0c7e38d531cc601ac0c28199033a3a4c6ec804101d61dc2035c00901ba1034002843f1dba4b244278fc71aa6398c025817080af389476f800d1db60374206804b0012360401e803b007e1ed48198d5302e2398a01fcd81001201ca01dc00d1db600f406e840d001206144288dd9034206747498e631d6a4d82006c00501ba10340048445086e360476e800d1c4a14ec01d8edf00de4b246ec884f1d123f1c0ce80808077360476e8e250a76030c050400d800a0004006848900d5003602580dd000a110c772894f001a3a4c21b8edd088a360420680091dbe00fc0e38057030a067401d8dd91dc601bc264909a80af071c0048e891bb201bc29a853725263b8a01fc04b0232015409c80010096037400284431dca253c0068e931cc606ac21b8edd1dbe12e42228d8101e21034004818500763b8c26481cf01ca0a7484d87cc807714dc06092c4801b046402a81c11f3e3e0c81c81990ece0b5c08b880b230a31fc7aa8ff506be1c42002c04b1dc2003476d805500763b8c00286111d26071401f81191f3e3e0c81c819903461d9c16b811710223d548f58fc1224500fe0068edb01ba10340048e25007e023c04a894f1bb23b7c77284470872360403a8edc807f389477080050c223a4c01d8ee3001a3b6c06e840d0012031476e853b01e6111c6c0803f0f42162c7e38d531cc6169476f903b00de11bc02b40f39c4a031406e8ee1000a184463e8e92818b0374770800d1db600143088e93018a00ec77184d301f214d492940c5881a002406280bf096e12cc25884dd09c6002c7738edd1dbe3b5421d8d8126ba1ef44128407059242a46ec400580763b8c0068edb1dc20374004800501fe389407984b309623b7476f8439012a3b940058ed50e3a2e6a07fc1191f0640e4480876705ae09cc08b40f380763b8c00280f30a6a14ec76e84d324a503ce002803b1dc6003476d8ee101ba103400080f91dba03cc0dc81b31db2398c08d81991f5a05a40cf91290b163f0c1b98edf052240ec07ec4731bb103e601d8ee3038a003476d80551dc203740048001071e10e421d84d31dca36044a780f501ca0a743e88e63023605a4107803481e73b8406e840d00123f2c00987b501e6471c6c040f3a12e00160068edb1dc20374206800900023a4c07c8005087622a476e8e250a7612cc0d680130fee36d2009c84920660fb40098142800b3b84749800d1db6) (ReplayFast.packedGroup 6 0x387c003c4c72072376c7c1854b06be0c5a001c0151dba004c76d800d000a181c0048001000e00c408d8e63002e000c6c0803d006e3b8401f87b50f7640cc3fe8d5327b6020c77184f90c3202d47498d5d1bb100de0018d81000e046c73180151dba004c76d800900b6392425b87b51dce40cc41c85351aa5005e08f811d0062005476e80131db61034211842900e5001e0098edb0002001c206842b002d001e01b8e63000e043c74980131db6003400286070012000401287bb0ffa35746ec808f009a399405a81390196344c583400780263b6c00680050002001c771861b0c323b8408090971b02002c01c8dd8800f00dc731800900024f6c7e387bb000e00ee0098edb001a001400480011c924b347708dd90c3e00e67328f6b016900de009800d00723eb40b48e91006d00e601c8ee30a72005476e80131db6003400286070012000474984df0076360401e802501da1eec43d85810a5600dc09c81811fe2014c00c403b808e3bc201cc013001a00143118f1b1d5a00de09c80531f85009601e9360802b004c76d800d000a181c0048411002a14ac2e88533023e0094712853b264e21dc4249033097e4b246a98ee309363b7a012c005002a17440098533023e4e542958edb0712104400490391d263c2403c4015801a00546ec804d01a600dc000800500263b6c20883e10a7600945ac84f90bd21132012c53b027600dc000800d002a376473286fb07c2004c76d8005001215542f885f91d86185c73181031dc1005601b80131db610441f0800d000a181c00480251dc213e400a8e250a762d642aa85f10bf218649cc8e930072398a00ac037000a004c04b85d3002a1bcc255403780263b6c208800d0012000405a8dd9006e3b7c23b803b1c4a3d2c6c08851259a029c3da85350a6e20fc81c8ee320263a4c0e7818c807700dc76f8001001a02d46ec80131db61044004853b00de001a01bc001001a02d46ec80251dc20f84002860700120054712853b006e1cb430c8e930072363c7314039a72e357200ac0251dc2004c76d8411001a00140048f4b1b024b343da884925623b8c30c81cf25863a4c25e8014806f000400680b51bb2009477080131db610440028607001214ec01b884f10a63f1c43d888b0f7e354c2c392cd1cc600646c0811b225201fc77181bb0bde162c2c78705030100960098edb082200340028607000212cc08080ef00b613a46c08867115241349658e248027003400286070012000402a802527c614c42e985c91bb200ec76e804100723b7c7c0859d27863b8477184df0e5a3b9c07785371f5a3e7c731828f1c4a2b8c08a8013047a218c38184ee808300ec76e8417083e015c770403b800a00942e985310f1201541c7804107ba0f5c21c88f9192e3b9201cc001000e12e40068001004a4f8c6ec800500124b3405387bf0a6e21ac771805d0c2a3b82012c00d0012009476e80391dc23a246ec804b1dbe00ec6c08043014d00ee01c803a809700e477080251dba400c6c0841f00723b848018d810722122404a800d1d1237640128edd00aa002496687b50f7640cc3fe887b009614ac1eb83dd0886432c7bd811902363894731853b1aa5012e00680050c0e002499385811c4a14d429b811920723b8c89480688073009476e800d0012000420b803910ce41a40288edf0096376496680068097124c05a4039804a3b7401c8061082e12cc26c8055000a181c00480031b0203d4025805d09d2376476f846f259a0f5c1ee87bb08a61ff443d865d0032161c29a85370a763b8c7128893207201a67318d5d1d2501860068e9a80bb001430380f5009603f42744051882e413402192c880733b7420b84b3001a00143038001007200c41c880cb1dbe205c6ec80ef08e6002c2748d8110ce0144826809c807314ac76e8417007201446c080f500d603d420b84b3000a181c02584e91bb211bc03440518a563b7420b84b3000a181c00480c716b216042238fdd079221dc772884900c20fc201cc52f0a563b7420b84b309b2001430380090a6a160443b88791092219c9648edf00a217c401c4051a1b6137a01cc4cf25ea277c2378dd901de13a2012c02500a23602012c041001a00140128ee1264a10dc89280b90a5e00e46b680e6807310dc26380010a0900960128dd9007201041c78055001a0014303800908624b343df886b001611bc2398edf012a13348b18f8d00ba4c8c03a8ee70e2a3b9421c835301720c240b58da907a501d626c8607000236cc77293371daa0ad42bd80e480bb000425a84b71dc63b9c2f885f524c2102a005c00908624b343df886b0f761ff4074800d000a181c27484b5096e12c47718ee71dbe44a404a84071cc63b546ae800b1d25009600680091d123b840288d8101ea10c4012804a80a3015400091ce80830e3c00680050c0e002400081130232046c7128e63036601046ec80b51d123b8402e808302861f8c4358051009700347448ee1000202d4002860701ea10c4025405d8012103421d8d8101ea03da020c1191c4a046c73181b301120174014838f000a181c004800100ea103421d8439086e36047728ee101d24b3402087b5030e40cc74993db1aa63b8c29a81c509a620e40728ee7053a3d0203ac1191c4a046c73181b3023e047408980050c0e00240418143207a3f1c3fd87bb1aba3a4c03d8d81259a)) (q (ReplayFast.packedGroup 6 0x23cc04f8a0280e3006c02e89f911d6175c1e18e95026a406c4f18349069627cc12b89f080bb01740018a0100e2280c351806080e3017403888f3140d01c600180711401017629587810efe000c500805d140e01d4230908710de22fa03ac05d140e000c50080ab00ea27c41a3831913e501d602e8a0700062804055801b11d601d44f9834913c60c7c2d6918280eb017450380030082280202ed20f11e627ec5018003140218bc287855900ea27fc47889f6802704d44fc40038036000c02e8013140e20744f8834b017a278a009c6bd23c5000e00d800313f6004c503805d11d615744fc83c91d5a047c28d8f7b02ad004e02e801b0d7a0fba001c05d0006470c00d40038036000c4fc80b513ee170c503815700c223ac40e8225043e27c403d801311ce280a05ac05d13f2000c05a87451cda27f42db88a7117e281c84386a1277a006a05aca0700c21ba405a40bf8446432a02ec9ff017e27e43d2805d0007000c00d40bf80ba02e6272801a80bb27fc05c8a450036272c68f878913fa244c50185e300ba237c8a3806080bb02e44ff8a070e82055c40e821f13e204d44f18ffb017e01744fb40bf93e223ac7fd89f707fe292205cc725140d02d640e89f0800f11bc32388eb013e27ec05a89ff0f32174497d939512420c0421c83b914ba001c6af40b588de304c641809f13f60e8c3ec87872419027e03086a30c5e027c3cc86ff016a27f474883a321aa207c44b84d91eba0ea474740b58b7214542f5850b228e237c44c88810b26192a04fc46f00c227fc609809f13fa177c285409f9d220e8c6414061813e2ea49078061171102a631c86350d61029e28b8fbb0d8901860308b9b0aca2812050c2d7067e1f747e181ff210205e402988fc813f018456f4039a52e00e2003c01d000d027628d83a0812f170c29640958d5e3522049c525056102463208970811f16dc94f40838c7e075a040c79d15b901fe06a820e808f011c4c6407b85ae45ca03cc64307bd01d62e1849c80e718f4141406180c2384418f8073175201844ac80ab174209740ab881d085901ce03083251c2101865028a9d0f3a2564030920f064a23cc00d8ba51fee3f743ca877726061a8435e82111ee61cd4039824f17422df43178029105a2cd427a8ca716de19342e3889e80c32ea4030857716f901865d480610ad62e22030cba900c22e8400f82d7025e04dc4ac85170ece05fa030cba900ea15ac8438b89195a018203ac81d166a0b7410f82250e822a744ac88c1007a2dbc37b83cf06ee2922039d20f0abe2e22035d087118a1ebc37f90ef22b601448d4923900d501be03e908680d706f425a82a3065101a643086c309090186350894f00fa1ab441a8d34806f0f0c6a384f91d5a00dc25685191cca40d4345405d826a02a202dd10f25ae0b5c18f8a191eae07f42ff403d869600f202bc64b113222bc44b8f5d0dca1bfc89b8c83228e4b9439040518dfe1aa48d5404b95022c12024cc5f147204fc5fc40438792010a001c6bd0005010e35c858e80830c64055403fa50a198a01ec5c70dde1e8a01dc35d070500e677a833e806f3a541e34029826e1064019821b234d009622f8064802f1d2c4478674802b14243ac40138dd21aa48994005800a378486589370c71001686580050a6a10340fe80130cd60ff465b82f30eb600540488093011e02544a78df31b363bf47988f2b1cfa03a499084b9109e41347e381471c6e0c3c78c81b5268500560098635219607f43588cb68027432c86b905901aa18e2006d1e113b5002e3c291d907ce0e02002d0cb0092163c21d83c9078a22cc6f080031f42440c0028657174e034432f8819084100267eb8554800b01247d0933f11660bbc0024007805200bc551400580024b4c33740038ebe000c002811925c1001600192fb0ebe1fac3c28005000e42fc3d48eed0cc1001e97c87eb0f0a001400380491f420334190814c800f19a433183cd1dda03246e6400580064bec3af87eb0f0a001422883cd078a114c264850701921ea44b28dcd0a823eec3314005800611441dd87eb0f0a4be48ab85550cc60c848488f7a80071fac3c3875f000600149e88ea90646084a002c3fd0fd61e141fc858f0c6e4fac2104003a5f21d7c29f90cb0e02163a000c005001a004c76d80151dba000c712811900023b8408080071e96360400586cb1bb1001e2e893950a663a4481c84df039e168a000c0151dba004c76d8005098e000400385d1272a14cc39a873d0fc24ea46c0840d007a00fa003c0031c4a004c76d800d1e963604215802500763a4a000c0151dba131c0018e2500263b6c00680050c0e00243dd887b0002001c0b58535272a3d2c6c0842b0b0e005c772807d003e163c5ae4017801a000c7128005002a3b740b58543224a237417682dd01cd001e00a8edd0026003400283991d5a3a6a000c7b71086005476e80131db600340028001081a10fc27c843d1b0202d47728fdd007a37640038387072e0fdc76f847719ca0ed2003c0151dba10f4772894f000a3f7427c80031c4a04640098edb000e1cf439b873b1fea3adc33280190c922e8a003c0151dba0004006800509f202d46ec843d1dca253c3dd87fd098e000c71286070012001c7498d5d1cc61c2400b85470faa0cac3b2828a802f000c71280050232071c4c38001002a3b7421e8ee5129e) (q (ReplayFast.packedGroup 6 0x35c05580a912fe44240ab88bf1102022404680ef12ee07ac4b680f112d23c543ce859712f503c60468089117e22040f5896d10ba3614757897a81df22f47ae88bf10ba03bc4b48d8511ca25ea077c63701ae1a542e690210dfa0aec7da827b19de0a52054c0d7015622fc42e881b11820234043808b0dd202a4108827f129a0d2c1a3890b125202f416c89491b9e220c49781fb128102a606b80ab02ae2532038c8bf113201c437280a901d7035c03e808501120234043910f063e0b5c96b821b04223b1432689530c5a1d9439f80eb1cee37b40ce823e81d71d9492a839d006902a632380d70112021c0458041221e0c7c96b8f491bba39a44e0819d201501c645f888110ba206c06b8085011202344a6831f103a4b5c10880ef22120c64054807112e6166c4bb88e501d625ea077c08701161ba413f8347063224a2076c743226103ae6c2846512d103a637f806081cf49dc74540d78046257a058c085010e02c406b807d0ed6443c18f812b1be6484c36040d58bf630ec79a40b38aee000a029c0d5026a039c055806f117e035402986ed04ce191c3a08019042241e418f82d7260e0c6407480b3178903a65548aed25762c4a073c0d500a6039c00d8d4713d1039e09a80d58156099c32392d7221e3d2476580d5068e2f9206ec3fd1ec1035603e80a50dda44ca029c185003e014c069c21125ad014e0c282670c8e014c00f807d06961bb41218019210e22fc44c864d0c5a029403e82ff08e9014e1a586ed003e01f41219079187a421c2e086ed117e2264326862d014a11d45cc8053040d02d67678e9b1f65001e00380b5000e2dfc2af8b8a819b06443f7920681930d7c3554045818e4804064821b20820112064c0c7240204d402283cb0772351c52486f511dd0026811880d001101163ec878901920a5c02282ed0f0e0bbc2c18b071ee61d5c1fa810d0899011602280c99a8e031c74c939500460b4410e86c10bd21c9c22840458fb21e248e492171a8e3a4414d804509c211341fa8a4900661bd432282590db64ee436f40c78a2e49cc09b86f5025e01ca011c3250045030602f9328813f048c468403ba19200ea011c01b1fee1adc900879b0eee1cdc0668e1101a61e547b980530ef61af439988f1004638540b880c726561bd471393a30dbe3b240518f3906fd008e3cd87ed01821adc7fb82410ef6006c35e87950422018401180c9019a2e147b993031c221bfc206877724021a8439a80290ba23ab46f7815b0872113c2ee914711c61ebc39082c306fe0d5c04f813f045e358a069c03308323a6a066c795042203043cd806100461dec00d86bd0fda2e143ca821101821e6c03080230dfe1dec00d86bd0eee1d1c39b8ff7019a463c3c8834d25da0dfc051833e819b1e5410880c10f360184011877b00361af43bb86a10e6a1fb40668b970ab22de2066c6ff003620b45cb88e30f5e479c1cd40c98f2a0844060879b00c2008c3bd801b0d7a3fdc59d40c391b6229c49240c18f361dec35086b7018603240668e1100361e5435e821101a6341c6808afb0dca1d0c060864d0e56031c67987050bd6425462a40c181a61adc06680c11c22030c57d8cbf0f361dec00d86bd1a021d0c68386e5113a223423f80c70e09034e3ca82110f361dec00d86bd0eee3fdc35b9201019a384406486a10e8e1cd475685d101a641fc014882d0746113c0ff815b1afe177406e80d5185e2c6453f8be9225a337206ac4d7112e3d7406a40dd986a338c58f8a85225a2fba06ac2410f260d341bf8d8b05862aa46b28fbf01aa30442e38aba81ab4d54150847b1891034e3cd87ed1fee4c0a066c6b7173203242b280028187030c064c79b0fda1adc5c340c78f361dec00d86bd0eee1cdc70885c9273a3852061c52b0f361dec35086b70a1e006c3ca86bd042215640618d311a6603045f580c519c5030e35b80c30f361dec00d86bd173d030e3cd86b70ef61a843ca82110a1e1b9406180c50abe2952062c3af22ba025a061c6b70ab214ac060855f14f103063cd877b00361af43bb87371c221e0c70a40b58aee15ac5b940a3a1863f62016c2d7005a2c1a050c63720ca0c1499f88c680eb1d0c7e740718146055a02ec07d0ed9004e1a891cc8007001c001801312ba281a009c01300ea0182009c013000e04d40524013802627e40018061000e1bcc73f8a0700ea16dc4fe8e6d0aba27ea009c135000d000e4fb800300c2001c04f920f026a100a001c00314020184372800700ba1d0c50386af210e22fc45385c30025001e00389f900c201c405089ff241e1e92050c061013e01c60018a010dca001c3b0805d00e2281a04fc79d0006280419288f314061e54108802280eb000c50086e500ba01c63579132800f006c0038071064a281a038c07500ba000c500801f00fa44cc3728060800f01d40018a01000e281c00f807d00e1001e0018a010142027c35d873d00c2280c416800713ed027e050920b013d028602e800314024be47ee8fa713f627fc03085bf1405027e02e800314021d0c35d80610802280a038c0750006280400f82d700e101d64f185c70b1a3a544fb4071a10e22fc3a4805d00062804475868723261bac4f889f701962c1a02ec003140223ac02e89f900e2281c09a89e3003e0d244f9831f06b20fa4050866c80e301c44fb805d13f2000c500920f13f6) (ReplayFast.packedGroup 6 0x4d40588e95002a01346a3800301aa159419840d5969630b42b68d188073098401c40b1826a1bcc1e180cb0bae4a9c0588a4881934e3c5a5404d81aa013427984fb1a8e0b5c09b812f25ae0c7c76b8227260e00ac064880b21920a1a06ac3c30bae1bec95392d70436406a066cd9902ba3a82026ce95009902a616b910f25ae0c7c885918c809b20b402683c30bae1bcc251846309fa44146a3873901523c42026c82d0de613f402683c30bae4a9c6a38f57040a0c7c2ff40a98e9e035c22a409d8e7214a2044c6e51705010e49990fe802b008c00a40178ae2000a00ac043011218bc5ca80ab002e01bc45f889900fa191c96b821120f2193c37683a317c20c7c00a81291a4102265ca80430156191c00a89431722022400d921f00a102265ca8015249a01ee09a872480a31d94887831f25ae2ffc885861d069a0372021c015008604d45ba4043971e2e5400a80bd0ade2e3201bc6fd0dfe022200ac023172a00dc04e8043002a2a540308b2d0dd21a64899801f00f603345c78051003500de054809d08ea28ec01b801a81532c8c05480150d32007c00d913300862e3c54a806100f6033402840a993ca027606a80f101aa005434c85b301e6006c054881d0ed6027407b84f901f218a406383c301e903e600b8b9081ef334400b8c931615027606a80150d320b5c00d80a90ed6027400c822104361bd485e8c8d077a129a04ec0d5002a1a642d980a91476006c27c86fb0952027441640f381aa006c054881d0ed600544e680f30d3216cc63b89b509f20f0c6a38533013a03d636082f681e703c406ac81d01a902a640e80a901ab007c5c740a9903a010c3a0806f117e02a46318b09145203c496d40a9803601f440e876b002a03c434c8425014a0eac00b8d47063e01ac016c6f5217a00b2035c6c101a9010e0218495003d010e030801b171e12540ab9005103a2cb43748a95127e10343a48741002a010c5c886a925c602a40354043808637845ba855d1701014640e8b2d0dd2055c1088741050201445b391551721005600a8b8f01e6008c5ca40f381e60054382831f003d03ce54a83491691005607980f5103a088c07b8349002a2c3a07bc01518cd03d607a8aa706922ed207ac34706962b22079ca9524920d2c59640f1863e443c37190bd01e218f406d81190a3903c637190bd25ae088c7fb821b221e0b5c65880f1025e136c7278ae081e31b8c07792d704360d8400d90bd221e00d4134822315c103be18c90bd25ae086c18f910f05ae03bc0788cb1046a0c541438119059e0aca078ca3f01b503be88782d70c7a1d9418e873f0f1e02d2058c645005e098c17280b1204245d2076c7430e8a2e8c5bf80eb8012006a06bc4d51191033638b871b091d0306429808a81770eec73940918dfe1d443d188db00ea34f486e88a5115e06f4329872105560242058c2e5155902a64608e2c814f0ad4160408d83f208ca00bc6ff0d4618bc37282f300de005c8ad805120f21c8c46281f511421ebc83684a1235212cc07d808c8147174c1b2409d810a3b3a020c041018101ae020806a81230104807408d808240c2045c0410fad018e0209106807f1e149c083812192042c873400d8116003435c86350eca0fdc3498ef3126e3dec865400d8d7218d43b28697203a018c11d83f70c6a1ae434b91550de224dc70c803f001a167c7c6408b8d7218d40488765126e163c92a89648113383c5d3408786fe3f0c0518d8a810b086c11c82591bc501ee60c8b3880e30c745e24029927a02ea007c1850b1601144b0800f0bba349401485d108320bbc22e837906ea0bec72a81e703de22ac14984f704a60392007c163069216ec2c580450012000c0078cf70bd22d7c98e80cd1dde346c68e87f501d9003e00781631cf634fc0228009063e0de41b58dc71d020d446198c23182a1bac8ed400f82c6000c73d83490b7606140228e5703b20c7c22e918b185a14541a88832801324dc1e4812f0012146c62e400987923ab4004800f172a178c5ce400f801217742e585a908d60f240978c5c80130f240978e91026e37341e48ead001e351c03d8d9713263dec1fa91ed0012113465484c51eee18042aa400f879204dc6e6800f1ef6365a007c043196a0f2475685fb05de0bb439f8ba70ed21bc404e823500f23b240078f290ce23cdc3898f6f0d4d015e020805680bb0b646d7825b20020da47e1404180c2035c020807100ba1db4354895301ae1a8405580850036253441a8cad1276157449a40718e92035a020c8bf11321fc440d888100e202a406b8085011202344ec80ab05ae4b5c02089cf03d6165c2cd89bf13a6271c2e88767014d010606b89d901564b5c108910f0082267c0428087011602c4017821b07e6056c4c1834704fd02c606b89d901564b5c88780850112021c113859f01d61dfc3be86eb032a26cc058891e815322f47ae88bf1102230406b8741010a022c054801b103a055c108821f044a260c07789cf195638ec4d98861123e04ac1ed8f7a81df0b6406b8085011202340f58883137e0ef44e940a9933e035c45f80a9110220c440d8089011a021c045881d25ae08444c18347066609fc397877d0dde16644d9816f139d02a606b881d1062267c05480ef12c502a6044808b068e0ccc16a899480e301c406b80ab01522532077c08901160cd2054c0d7103a)))) (q (q (ReplayFast.packedGroup 6 0xec0438d8b04c61064368818505b200e404080e505723d646bf8e9b21ee023406c82bc80771e740f3803a81cb03f409389bc810f0c6407e879d1f3a35f4378801b05b200e46ff8f59030a02046bf836906d6189c35f812d01ca044403b817102720d1408f86d10279020600d80fd1afa1e74043835d01023d64096911881533bbc0cb80a9013602aa04fc2b90426027c2f34149a71a352c19d8307139103562c8845701aa17649a68e5280ab131480f401d8042007402a8c5c828f10342744145881a0fb20a1c58b1ffd05062c58180802b16ac00a413d8b5e005209dc465002904ce2358014825b17cc00a41298bea0052093c5f1002904960bc8014822705d400a41058a4a0052081c5cb002903f62e4801481f7147c00a402585ae0092062c6eb018902de92680b68073033c01c40f98dea42f2004c4e50011038e0e4885a819749343984037806e1e4203fc8e5002900a637a825b1c7a4f843ba80290d3a0f52021c55f000500ce03f80cb01ea171c07d81050226049445c80430f02038c00180fd0b2a00cc09340e38a32006c1708af88197049408280e31cda00542dd81030196052c02140e381c6010c3b18125020a4e5428b8921022622e451081d308d618f492a91110aad038e0928105272a145c02183cf0d660f04089848b117236a2021c07f020a010c09281130a321acc00d40438236006403f8113024a04142d980e30252006c28c80f9069a22e47568911077244ac021412980fe038c00c81250226146408d81051d5a0e8c1ad8c830bba136413a8f2681f323a42fb40e381c6171c07c41278156171c04a407f80fe049607a85c500d50416082807f0149048e4c7801a801f011400780f300da47a4037412180d60134046401980322e8a064c019019103b600c80ec806f006401b40eb803203aa08ec0190661003e00c800e80130064004404b8032012a024c0190091046e00c8ba68233006434f41178032307208ac0190cf5044e00c8bd2821f00643d6410d80320efa02cc01900b1042e00c81e481b3006406c410980324f22083c0192339041600c91948207006449141018032308a07fc01918bd03f600c8c1481f7006466440f98032339a07bc01919b503d600c8a9e81e7006458b40e380322c8206fc0191739037600c896081a700644ad40b580322f52059c01917cd02be00c8c2c8157006462640a980322ef204ec01918e9025600c8ace812700645a9408d80322dc2044c01917b901f600c8b8a80f7006459b407180322d02037c019160901b600c8abe80d700645bf406790563d748a48ff280b7146400a405187f224c201cc0e3007100a616891b11dea05dc1a1401f996e07f46f04019803215f400140198036007c0308019172e20743a48b2f0dd200a40288a971ce20d2c3438cad0e49014600c807a8053013439240198006007c00c881d147a007c40e801b000601145604019803601843a0802900a21a844a7807d0d5223c400c821100b6326c41a86f10c6e02f41d18c89166601a45b6405b80fa1a84659806c80a3006c0308003003e01445988bc7210e22fc460805b153204d4560405b803e1d041a5803d03c62dac0268b7880a3055c47882e90e92006c8e1800313ca32943438577151500a60018cbd00521bc47574029803e28f2013c0292469009618f8b06803f0144243801f0dd601f403788bf1132009400c821100a23b1401386470ed604d402d401f80a204d400f86e50d5e02ac0128019042241e401380510c8e1dac02dc21b06320c7c06386f510be42f4016831b00d5014e7838946803f014409a8051004a009c00f80c7198e217c2b18cd880a302ac0598051004a2d92028c051004a022403788bf113201f4013876b00a60b5c098924d25ae136c108821b0c9a18b4142405385ae009c00d86470eca43f496b821b063e0b5c09886f5217a01c48bb88b30d061542028c025011201bc45f8899118201f40138741003208443268ec50c5a0c64110821b00a243b433c88a7002a2ddc2e38af50126245c41b4051804a006401382210632022403e806f117e2264108864d0c5a3b1423f87650a4100ae5108014804b006c013876b004a013417d84da804b00ac01386fb217a006c02680ab08260094887831f013a0522012c6fb217a086c01293a6805702ac8878027003602ac16b86fb217a1d9431e873f010a239c16b87650c7a1cfc042802b25ae32bc05a402b815e1e3a013c0510dca00ac055806f117e226403e82f30c8e1dac96b910f063e084498382271e923e8c328800103e6080c0468efd0d821d940548bff06c2014c407885300b61bf4711802680b701f477e806f118a1ebc04a8eff081e1a0477c405380de22fc44c8fa305e608c2028c02b015601bc45f889900fa191c3b5898501a60c645dd92d7221e0c7c9c582271e92036c02886c117de3b14033863101be0d7c33e8de680a3261488792d72716036c1138c3d003601444a3805b274d00ae02980ab00de22f47ae864700364b5c88780dd2716089c1a6836106be00ac7ac8e33063e1e748808e8f223503763ce92d7063e0b5c1bf930727160c548648f6c81af3c9c00a407f809a006a019c5190f3a172400d907f026e46040198a4703ce0202019c033019e01fa06acf211e3a164473a40b1889a006a026c023009a23c405880ab1a8e3b5c79f40b191e2) (ReplayFast.packedGroup 6 0x140228c408023013408b400d800e001409a8033003617443ce800900321d0c026804510be043c08580f5001a233c3f980a903aa020c03b8c9e801b001400d885f000e04d400480190e8603d409785d100b60204756817b074604f422b80050a5601ec2428120800f001409a801b0f4e1064017800700ca098c0484007800a1e9c20c821b00b90016076800500c2001c00d831f0026003408d86ff0ea20b5c887801d064e005c008810b0056010445388db21ba030c457834d0bba1e1c3ce872105860df47cf81691cbe4dec00a4005800e006c18f80130d4201ac00280368027001c16b831f002e004470a400780e2018400e8327002e0044085802b000e00640b9882f00ea237c682803b023601041a88013009e243c37e82450c7a1b8422b8d050032004400b807b00d603d40b6808c800f00ec08d80110036007c003403b80c21bfc029401f803e0c0a008c0110bc24414021801d064e006c00b8061026204ac84490971f423f8406d80cf0076011c1b386fd0dfe0e0c08d87850ad20db402b403b863e49cc874803b01f500460018017026204ac01f92d71cce4b5c10880430ece0b5c18f8185003a0c9c00b806101b631fc0bf8cb100322ffc9838f4901f61ad41b0835f2142046c233814310222b6c06881e91fde41146aa80cd01aa004201fc12b0262010c00e832700c2006c00b8dff008e036c37e86ff02360ff43b18c9100ae2b5c88584090de61b8401f82eb21fa48842bf873f046e03ec6aa805501c20144186403f9bfe477c8d38d7b007d011e0388755008d015e31e92fc80a71d44023c01d0056005c020807b00d601c41a387450905005608380148087136c02181ed0f3a006c00b84f70baa011c31e862503da1e7400d893d09f213fc05b80e31eb2029c27b85d51cf21b8409880e7109a097c065404383da17543ce8c24803b01ac0498017003a00de021807c8057029402c801b05ce00ca00bc061008201fc046805300e21d5400b801904460bf402f90cb0236037c35086ff09ce22b41a8805d0125005e02b805300e21d5403f808d00d60184051801b00820ebc00b80df249a008401580f51a16023c049886d1eba00da02bc07d010a015c00c408580d6017c2ac80de80af01ac287805300e21d5403f808d00c201640518041012e21b443a8f5d119e00dc08a8093249a41f406f405380fe023403580590146010418c92d7063e0844111801900a601f428780c5012e1a8443a88cf00ae0452029c0f925ae088c00c821105ae0c7c030876700a61ad408d40358266049401a40379b3a096c37a834d006d01fe37d8e4f00fd01de67d808280d301b403791e90129019e0c2804b01120d2c6fe4063951a4b5a02fc2fd0041014e88782d700a60214473404f8eaa22dc46d882f0dfa013c4874059811a170c035404f848a42c2020c06100821b9c04640418dca006408c8223041100ee0a181a6804f177406b401d804e02ec03d8045003a046c18c8061010e006c01d806b01ea01043a280588083017c374875105b200cc022853500d603d4038874503c644f411590dd11b6233c2f688a3115e21c41a681bd05ea221425a87210682362c162815f048a0104031808b10c6222c429804f10fe12842898144809f1ba439082c5096a1d14316862f00321bc4027886123ce08448a585ee809f02340a3804f213a04ea01dc045003a0184374811b0632021c3a8801b006614d403580d301ea01c43a281e321ba236c44688a3115e0d340de83551012362c122803b058a01642f686750cee12d431980c10289016635081650b1e432c31b86f107460f141088069011900ee374872104fa1a840568164803b0b6401d86351a56234407d809105b21bc400e8263063900ee02c80451a0a0b643b187a70c7a234439f850d01f6006c04890c304c6098447383190006027c15b8e23007601dc06f803301ea178c1a588b700ce0be203bc0b50ae202ca01dc76305b218f439f9221008a00ec4788f591b4e498487b80770141024616c80b8808b006c0118045238600f40588e98808b02c428b882700460114026810f0a2e046c0048165026a00cc04880bb80f60d2c07a40918ea200643a1854f074614cc08180e90122437205cd315031e0d12058c0b1017203ac058c517018e1d9c09b80b1025e49cc06e80da8163419c3cb40a38e8a01aa050c53f016102462f180de804f000c013813501be15c4035408381061892043c6ff0235020e2b383a480ff006c02680df002f005c03540579c8205943b28d35129e4b5c16b80832305011e01e89b1007a18dc3788ec9017a1e743c585d101fa3a6c80f4021807a1be403f80570042011a02bc04709ee034401e80a30df249343ce92690c6e021c02b8667102e137c63c83752095021e26782ac808f1b1c0234057844600f2010c03d249a028c02b8e19203e00c401080ba80af1be467480a0808f02fc01ec8f1021a00640b2803d011a493403080d30066099c3a1811b0122045418c807100ae0ebc42f806a807b0594360810d0236006431787430f3a0184074808d00f600f4325937f074601ac2e88ead0fb2146c0238122807b225c44c889b1eba22bc01e91470e3e252c07a408181fa1e740f381290c49019618c8dff010203d416c80fd1afa044c1a286d104c60194082813c81030c6407e879d1f3a35f4378801b1bfe)) (q (ReplayFast.packedGroup 4 0x11452240038016001400d8009007a006c002801102160024026810900321d0c00180150026005c06f400b800a006c026863d001623d4008800d05b246f401493e104b6389c09b821b006a0244018901e801b0044005800d00360074007c003000a013400480190e86043400a8033008a054400f800f005e035c0af817b1952009c1a488b7105e41d4015402f800600540198005008a17748248027069222dc85b802b820215940574027800600140228049015603245a5809d09ce386a007c005008a054400181070a22050400780490192387200fc005008a0544001804d23e23f449688f3301ae003c083804901562d2c728809c803b04bc0024011826a0012005c005026a0014022801b025e05446ff800d009a000c008801d1afe002c00f806d00de03cc09f85e51b81007e00f800500360024026800303b200cc08480190e8601142b28066803f003406f401d8022001400d8009009a042400680030216005406f80050036002400c87430006005e0ec8033000a011445b88cf1eba1fcc0c9856502be03fc08e8101004e4d5200ac005008a01a4079400b85b200e431e80450a222f048f880991aae040c02d9261099e356c370813d0f0a002c16981490705004600280110035004e002801b009a004c022804b0006026c2b280f68027) (q (ReplayFast.packedGroup 2 0x4031811b0c5e04d418c810b009a042401992d704220e12000c005000604bc96b8211063e04d4887801b0012006407886f5005a03e4039868d01de046c0b286c1004a00041a6807925a61dca001c005003601340059201003a00440018021001e1d3400282d9026e01143b4821b06e1000e0018007000a) (ReplayFast.packedGroup 0 0x1180050036002400c80450006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33501 : (runProg 6 (evenMask 217) (s33501,get4 s33501 0) p33501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h94 h96 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5447,Z1805,Z1805⟩,⟨(R Z2451 u127 127),Z7022,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3735,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1102,(R (R Z4891 u76 76) u120 120),Z1102,Z1102⟩,⟨Z1945,Z5661,Z1945,Z1945⟩,⟨Z2645,Z7367,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z363 71),(R Z4024 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,Z5021,Z1370,Z1370⟩,⟨(R Z2077 u120 120),Z5774,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2831,Z7654,Z2831,Z2831⟩⟩,⟨⟨Z650,Z4232,Z650,Z650⟩,⟨(R u96 (R Z1655 u94 94) 96),(R (R Z5157 u20 20) u84 84),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u44 Z2264 44),(R Z6808 u28 28),(R u44 Z2264 44),(R u44 Z2264 44)⟩,(R u62 Z3193 62)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z907 90),(R Z4806 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1828,Z5474,Z1828,Z1828⟩,⟨(R Z2501 u108 108),Z7208,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z270,Z3784,Z270,Z270⟩,⟨(R u7 Z1135 7),Z4922,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,Z5685,Z1969,Z1969⟩,⟨Z2666,(R Z7450 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z424 65),(R Z4112 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),(R Z5054 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2123 121),Z5818,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2900 u64 64),(R Z7745 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u74 Z689 74),Z4478,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1706,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1706,Z1706⟩,⟨Z2332,Z6858,Z2332,Z2332⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),(R Z4841 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨(R u121 Z2548 121),Z7267,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z4967,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z5714 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7516,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z514,(R (R Z4159 u20 20) u84 84),Z514,Z514⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5100 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2228,Z6377,Z2228,Z2228⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7784,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4584,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z5252,Z1746,Z1746⟩,⟨(R u62 Z2364 62),Z6914,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4862 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5559,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2607 u122 122),Z7320,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3883,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5000,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2036,Z5741,Z2036,Z2036⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7592 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z605,(R (R Z4184 u20 20) u84 84),Z605,Z605⟩,⟨(R u96 Z1585 96),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u44 Z2247 44),Z6762,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z783 u32 32),(R Z4724 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R Z5289 u120 120),Z1765,Z1765⟩,⟨Z2403,Z6980,Z2403,Z2403⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4772 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1816,Z5454,Z1816,Z1816⟩,⟨(R u44 Z2455 44),Z7176,(R u44 Z2455 44),(R u44 Z2455 44)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3753,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z4906 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1951,Z5666,Z1951,Z1951⟩,⟨Z2651,Z7383,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z367 71),(R Z4042 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1378,Z5030,Z1378,Z1378⟩,⟨(R Z2081 u120 120),(R Z5786 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z2842 63),Z7675,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z655,Z4328,Z655,Z655⟩,⟨(R u1 Z1663 1),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2268 44),Z6822,(R u44 Z2268 44),(R u44 Z2268 44)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z4815 u76 76),Z917,Z917⟩,⟨(R u44 Z1832 44),Z5488,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2505 u108 108),Z7231,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨(R u7 Z1143 7),Z4932,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,Z5691,Z1974,Z1974⟩,⟨Z2671,Z7468,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4135 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,(R (R Z5062 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u57 Z2940 57),(R Z7751 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z705,(R Z4504 u120 120),Z705,Z705⟩,⟨Z1723,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1723,Z1723⟩,⟨(R Z2342 u125 125),Z6864,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z4846 u76 76) u120 120),Z1044,Z1044⟩,⟨Z1863,Z5537,Z1863,Z1863⟩,⟨Z2576,Z7276,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z4971,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2012 71),Z5723,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7540,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z535,(R (R Z4163 u20 20) u84 84),Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R Z5107 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2234,Z6724,Z2234,Z2234⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7800,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z745 71),Z4614,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,(R Z5265 u120 120),Z1752,Z1752⟩,⟨(R u126 Z2377 126),Z6921,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3692,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z4869 u76 76),Z1077,Z1077⟩,⟨(R u117 Z1911 117),Z5566,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2612 u122 122),(R Z7333 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),Z5005,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2052,Z5754,Z2052,Z2052⟩,⟨(R u62 Z2787 62),Z7599,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z623,Z4211,Z623,Z623⟩,⟨(R u96 Z1637 96),(R (R Z5141 u20 20) u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u44 Z2251 44),(R Z6769 u28 28),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u96 Z798 96),(R Z4742 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1777,Z5298,Z1777,Z1777⟩,⟨Z2412,(R Z6992 u28 28),Z2412,Z2412⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z4777 u76 76),Z864,Z864⟩,⟨(R u44 Z1820 44),Z5459,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u44 Z2472 44),Z7182,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z4911 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1956,Z5672,Z1956,Z1956⟩,⟨Z2657,Z7405,Z2657,Z2657⟩⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,⟨Z1386,Z5036,Z1386,Z1386⟩,⟨(R u57 Z2089 57),Z5794,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2864 117),Z7712,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z675 u10 10),Z4344,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u65 Z1692 65),(R (R Z5167 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2310,(R Z6840 u28 28),Z2310,Z2310⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),(R Z4819 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 Z1836 44),(R Z5496 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2516 57),(R Z7250 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,⟨(R u71 Z1161 71),Z4954,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R Z5699 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2678,Z7478,Z2678,Z2678⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4148 u20 20) u84 84),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R Z1470 u61 61),(R (R Z5067 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u74 Z2180 74),(R Z5844 u120 120),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7757 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4542 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1733,Z5223,Z1733,Z1733⟩,⟨(R Z2347 u125 125),Z6871,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R Z4852 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1868 u108 108),Z5544,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2586,Z7284,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1222 96),Z4991,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2019 71),(R Z5729 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2755 117),(R Z7568 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4170 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u63 Z1566 63),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2238 u108 108),Z6750,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7825,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4644,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z5271,Z1757,Z1757⟩,⟨(R u126 Z2386 126),Z6944,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3385⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3710,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1084,(R Z4874 u76 76),Z1084,Z1084⟩,⟨Z1925,(R Z5574 u120 120),Z1925,Z1925⟩,⟨Z2632,(R Z7343 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z339 7),(R Z3992 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5010,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2056,Z5762,Z2056,Z2056⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7618,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z631,Z4218,Z631,Z631⟩,⟨(R u96 Z1641 96),(R (R Z5146 u20 20) u84 84),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u44 Z2255 44),Z6778,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3115⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1790,(R Z5310 u120 120),Z1790,Z1790⟩,⟨Z2428,(R Z6998 u28 28),Z2428,Z2428⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z4782 u76 76),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1824,Z5466,Z1824,Z1824⟩,⟨Z2489,Z7196,Z2489,Z2489⟩⟩,⟨⟨Z266,Z3776,Z266,Z266⟩,⟨(R Z1127 u94 94),(R (R Z4915 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z5678,Z1963,Z1963⟩,⟨Z2662,Z7428,Z2662,Z2662⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4092,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨(R u121 Z2115 121),Z5800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,(R Z7739 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u74 Z679 74),Z4380,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1700 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2320 u61 61),(R Z6845 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z4824 u76 76),Z958,Z958⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨(R u121 Z2541 121),(R Z7256 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z297,Z3837,Z297,Z297⟩,⟨(R u71 Z1169 71),Z4959,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z5709,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2695,Z7495,Z2695,Z2695⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4154 u20 20) u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1485,(R (R Z5094 u20 20) u84 84),Z1485,Z1485⟩,⟨(R u44 Z2196 44),(R Z5866 u120 120),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z2961 121),(R Z7768 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4560,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z5230,Z1740,Z1740⟩,⟨(R u62 Z2356 62),(R Z6907 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3353⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z4857 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1893,Z5549,Z1893,Z1893⟩,⟨Z2598,Z7305,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z327 71),Z3879,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4995,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2030,(R Z5735 u120 120),Z2030,Z2030⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7588 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u96 Z1580 96),(R (R Z5129 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u44 Z2243 44),(R Z6754 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u57 Z3033 57)⟩,⟨⟨Z771,(R Z4683 u120 120),Z771,Z771⟩,⟨Z1761,Z5278,Z1761,Z1761⟩,⟨(R u126 Z2393 126),(R Z6961 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3727,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1090,(R Z4884 u76 76),Z1090,Z1090⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨Z2640,(R Z7357 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z343 7),(R Z4012 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨Z2067,Z5768,Z2067,Z2067⟩,⟨(R u126 Z2816 126),(R Z7645 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z644,Z4224,Z644,Z644⟩,⟨(R u96 Z1651 96),(R (R Z5151 u20 20) u84 84),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u44 Z2259 44),Z6794,(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,Z5429,Z1796,Z1796⟩,⟨Z2434,Z7010,Z2434,Z2434⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,Z5448,Z1813,Z1813⟩,⟨(R Z2452 u127 127),Z7025,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3737,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1103,(R Z4892 u76 76),Z1103,Z1103⟩,⟨Z1948,Z5663,Z1948,Z1948⟩,⟨Z2646,Z7375,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z364 71),(R Z4026 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5022,Z1372,Z1372⟩,⟨Z2078,(R Z5776 u120 120),Z2078,Z2078⟩,⟨Z2832,Z7661,Z2832,Z2832⟩⟩,⟨⟨Z651,(R Z4243 u120 120),Z651,Z651⟩,⟨(R u96 (R Z1656 u94 94) 96),(R (R Z5158 u20 20) u84 84),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u44 Z2265 44),Z6811,(R u44 Z2265 44),(R u44 Z2265 44)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z908 90),(R (R Z4810 u76 76) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u44 Z1829 44),Z5479,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2502 u108 108),Z7209,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z271,Z3786,Z271,Z271⟩,⟨(R u7 Z1137 7),Z4925,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,Z5687,Z1971,Z1971⟩,⟨Z2667,(R Z7451 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1427 96),(R (R Z5058 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 Z2125 121),(R Z5820 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2904 u64 64),(R Z7746 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u74 Z691 74),Z4484,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1712,(R (R Z5181 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z4842 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1856,Z5532,Z1856,Z1856⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7270,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z4968,Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7520,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z515,(R (R Z4160 u20 20) u84 84),Z515,Z515⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5103 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2230,(R Z6409 u28 28),Z2230,Z2230⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7785,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4592,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,(R Z5255 u120 120),Z1749,Z1749⟩,⟨(R u62 Z2365 62),Z6915,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4863 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5560,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2608 u122 122),(R Z7322 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5002,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,(R Z5744 u120 120),Z2038,Z2038⟩,⟨Z2772,(R Z7594 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z609,Z4195,Z609,Z609⟩,⟨Z1590,(R (R Z5136 u20 20) u84 84),Z1590,Z1590⟩,⟨(R u44 Z2248 44),Z6763,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1766,Z5292,Z1766,Z1766⟩,⟨(R u63 Z2404 63),Z6983,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4774 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5456,Z1817,Z1817⟩,⟨(R u44 Z2459 44),(R Z7178 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z4907 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1953,Z5667,Z1953,Z1953⟩,⟨Z2652,Z7385,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4051 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1379,Z5031,Z1379,Z1379⟩,⟨(R Z2082 u120 120),Z5790,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u63 Z2843 63),(R Z7691 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z660,Z4332,Z660,Z660⟩,⟨(R u1 Z1666 1),(R (R Z5163 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2295,Z6823,Z2295,Z2295⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z4816 u76 76),Z935,Z935⟩,⟨(R u44 Z1833 44),(R Z5491 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2506 u108 108),Z7232,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z4934 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1975,Z5693,Z1975,Z1975⟩,⟨Z2672,Z7472,Z2672,Z2672⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4136 u20 20) u84 84),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1455,(R (R Z5063 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R Z7752 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4524,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z5208,Z1724,Z1724⟩,⟨(R Z2344 u125 125),Z6866,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u53 53),(R Z4847 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1865 u108 108),(R Z5539 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2581,Z7278,Z2581,Z2581⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u32 32),Z4974,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2013 71),Z5725,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2746 117),Z7546,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z538,(R (R Z4166 u20 20) u84 84),Z538,Z538⟩,⟨(R u62 Z1520 62),(R (R Z5108 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,⟨(R u57 Z3020 57),Z7801,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4624,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,Z5266,Z1753,Z1753⟩,⟨(R u126 Z2380 126),(R Z6922 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z1079,(R Z4870 u76 76),Z1079,Z1079⟩,⟨(R u117 Z1914 117),Z5567,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2613,Z7334,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5006,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2053,Z5755,Z2053,Z2053⟩,⟨(R u62 Z2789 62),Z7605,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z625,Z4212,Z625,Z625⟩,⟨(R u96 Z1638 96),(R (R Z5142 u20 20) u84 84),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u44 Z2252 44),Z6772,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3071⟩,⟨⟨Z799,(R Z4744 u76 76),Z799,Z799⟩,⟨Z1779,(R Z5300 u120 120),Z1779,Z1779⟩,⟨(R u63 Z2413 63),(R Z6993 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4778 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1821,(R Z5461 u120 120),Z1821,Z1821⟩,⟨(R Z2478 u64 64),Z7186,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3762,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4912 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z5673,Z1957,Z1957⟩,⟨Z2658,(R Z7413 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z387,Z4064,Z387,Z387⟩,⟨Z1387,Z5037,Z1387,Z1387⟩,⟨(R u57 Z2091 57),Z5796,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7718,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z676,Z4348,Z676,Z676⟩,⟨(R u65 Z1694 65),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2316 u61 61),(R Z6841 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z4820 u76 76),Z943,Z943⟩,⟨Z1837,Z5497,Z1837,Z1837⟩,⟨(R u57 Z2521 57),(R Z7251 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨(R u71 Z1163 71),Z4955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2680,Z7481,Z2680,Z2680⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4150 u20 20) u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R Z1472 u61 61),(R (R Z5068 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5854 u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u121 Z2955 121),(R Z7761 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4543 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5225,Z1734,Z1734⟩,⟨Z2348,Z6873,Z2348,Z2348⟩,Z3341⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3651,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1050,(R Z4853 u76 76),Z1050,Z1050⟩,⟨(R Z1869 u108 108),Z5545,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2590,(R Z7297 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z324 71),Z3876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4992,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2757 117),Z7572,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4171 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u63 Z1569 63),(R (R Z5113 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2239 u108 108),Z6751,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7841,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z754,(R Z4663 u120 120),Z754,Z754⟩,⟨Z1758,(R Z5274 u120 120),Z1758,Z1758⟩,⟨(R u126 Z2388 126),Z6950,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3386⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3712,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1086,(R Z4876 u76 76),Z1086,Z1086⟩,⟨Z1928,Z5575,Z1928,Z1928⟩,⟨Z2634,Z7347,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z340 7),(R Z3996 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5012,Z1341,Z1341⟩,⟨Z2057,Z5763,Z2057,Z2057⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7620,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z632,Z4219,Z632,Z632⟩,⟨(R u96 Z1642 96),(R (R Z5148 u20 20) u84 84),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u44 Z2256 44),(R Z6783 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨Z811,(R (R (R Z4754 u20 20) u76 76) u84 84),Z811,Z811⟩,⟨Z1792,Z5419,Z1792,Z1792⟩,⟨Z2429,(R Z6999 u28 28),Z2429,Z2429⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z895 90),(R Z4801 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨Z2490,Z7197,Z2490,Z2490⟩⟩,⟨⟨Z267,Z3778,Z267,Z267⟩,⟨(R Z1128 u94 94),(R (R Z4916 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,Z5680,Z1965,Z1965⟩,⟨Z2663,Z7438,Z2663,Z2663⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4096,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1391,(R Z5044 u120 120),Z1391,Z1391⟩,⟨(R u121 Z2117 121),Z5805,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2891,(R Z7741 u28 28),Z2891,Z2891⟩⟩,⟨⟨Z680,Z4393,Z680,Z680⟩,⟨(R u65 Z1701 65),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2321 u61 61),(R Z6846 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3610,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z4838 u76 76),Z961,Z961⟩,⟨Z1848,Z5525,Z1848,Z1848⟩,⟨(R u121 Z2542 121),Z7259,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨(R u71 Z1171 71),Z4961,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2700,Z7506,Z2700,Z2700⟩⟩,⟨⟨Z493,(R (R Z4155 u20 20) u84 84),Z493,Z493⟩,⟨Z1487,(R (R Z5096 u20 20) u84 84),Z1487,Z1487⟩,⟨(R u44 Z2198 44),Z6005,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z2962 121),Z7770,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4564,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5232 u120 120),Z1741,Z1741⟩,⟨(R u62 Z2358 62),Z6909,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3671,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4859 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1894 u53 53),Z5551,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2599,Z7308,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z328 71),Z3880,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4996,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2031,Z5736,Z2031,Z2031⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7589 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4181 u20 20) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u96 Z1581 96),(R (R Z5131 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u44 Z2244 44),Z6755,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z779 u32 32),Z4688,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1762,Z5279,Z1762,Z1762⟩,⟨(R u126 Z2394 126),Z6965,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3424⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3729,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1093,(R (R Z4886 u76 76) u120 120),Z1093,Z1093⟩,⟨Z1939,Z5657,Z1939,Z1939⟩,⟨Z2642,(R Z7359 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z344 7),(R Z4014 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1360,Z5016,Z1360,Z1360⟩,⟨Z2069,Z5769,Z2069,Z2069⟩,⟨(R u126 Z2818 126),(R Z7646 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z646,Z4227,Z646,Z646⟩,⟨(R u96 Z1652 96),(R (R Z5152 u20 20) u84 84),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u44 Z2260 44),Z6799,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1797,Z5444,Z1797,Z1797⟩,⟨(R Z2448 u127 127),Z7014,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z5451 u120 120),Z1814,Z1814⟩,⟨(R Z2453 u127 127),Z7026,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨Z1105,(R (R Z4895 u76 76) u120 120),Z1105,Z1105⟩,⟨Z1949,Z5664,Z1949,Z1949⟩,⟨Z2647,Z7377,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z365 71),(R Z4030 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,Z5027,Z1373,Z1373⟩,⟨(R Z2079 u120 120),Z5777,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 Z2833 63),Z7667,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z652,(R Z4244 u120 120),Z652,Z652⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z5159 u20 20) u84 84),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u44 Z2266 44),Z6812,(R u44 Z2266 44),(R u44 Z2266 44)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z910 90),(R Z4811 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1830,Z5481,Z1830,Z1830⟩,⟨(R Z2503 u108 108),(R Z7217 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z287,Z3787,Z287,Z287⟩,⟨(R u7 Z1139 7),Z4927,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,⟨Z2668,Z7455,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4124 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5059 u20 20) u84 84),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u121 Z2126 121),Z5821,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2936 57),(R Z7748 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u74 Z696 74),Z4486,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1713,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1713,Z1713⟩,⟨Z2336,Z6861,Z2336,Z2336⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z4843 u76 76),Z1023,Z1023⟩,⟨Z1857,Z5534,Z1857,Z1857⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7272,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,Z4969,Z1198,Z1198⟩,⟨(R u71 Z2007 71),Z5719,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2716 u84 84),(R Z7525 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z518,(R (R Z4161 u20 20) u84 84),Z518,Z518⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5105 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2232,Z6425,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7797,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4594,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,Z5256,Z1750,Z1750⟩,⟨(R u62 Z2367 62),Z6918,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R Z4866 u76 76),Z1070,Z1070⟩,⟨(R u117 Z1905 117),Z5561,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2610 u122 122),Z7326,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5003,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2042,Z5745,Z2042,Z2042⟩,⟨(R u62 Z2783 62),(R Z7595 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z620,Z4196,Z620,Z620⟩,⟨Z1591,(R (R Z5138 u20 20) u84 84),Z1591,Z1591⟩,⟨(R u44 Z2249 44),Z6767,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u121 Z3059 121)⟩,⟨⟨Z788,(R Z4739 u76 76),Z788,Z788⟩,⟨Z1771,(R Z5295 u120 120),Z1771,Z1771⟩,⟨(R u63 Z2407 63),Z6986,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4775 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨(R u44 Z2461 44),Z7179,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R Z4909 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1954,(R Z5669 u120 120),Z1954,Z1954⟩,⟨Z2655,Z7386,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4052 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,(R Z5033 u120 120),Z1381,Z1381⟩,⟨Z2083,Z5791,Z2083,Z2083⟩,⟨(R Z2848 u53 53),Z7699,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z666,Z4336,Z666,Z666⟩,⟨(R u1 Z1672 1),(R (R Z5165 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2299,Z6832,Z2299,Z2299⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z4817 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1834,Z5492,Z1834,Z1834⟩,⟨Z2507,Z7241,Z2507,Z2507⟩⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1976,(R Z5695 u120 120),Z1976,Z1976⟩,⟨Z2674,Z7474,Z2674,Z2674⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4142 u20 20) u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1461,(R (R Z5065 u20 20) u84 84),Z1461,Z1461⟩,⟨(R Z2161 u10 10),(R Z5840 u120 120),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u57 Z2946 57),(R Z7753 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4528,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z5212,Z1726,Z1726⟩,⟨(R Z2345 u125 125),Z6867,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3333⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3645,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1047 u53 53),(R Z4849 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1866 u108 108),Z5540,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2582,Z7280,Z2582,Z2582⟩⟩,⟨⟨(R u71 Z320 71),Z3873,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z4976 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u71 Z2016 71),Z5726,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2748 117),Z7550,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4167 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,(R (R Z5109 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2236 u108 108),Z6729,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3021 57),Z7810,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4628,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z5269,Z1754,Z1754⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3382⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3707,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1080,(R Z4871 u76 76),Z1080,Z1080⟩,⟨Z1919,(R Z5569 u120 120),Z1919,Z1919⟩,⟨Z2620,Z7337,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z337 7),(R Z3982 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5007,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2054,Z5759,Z2054,Z2054⟩,⟨(R u62 Z2790 62),Z7606,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z628,Z4215,Z628,Z628⟩,⟨(R u96 Z1639 96),(R (R Z5143 u20 20) u84 84),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u44 Z2253 44),Z6773,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u96 Z800 96),(R Z4745 u76 76),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1787,Z5301,Z1787,Z1787⟩,⟨(R u63 Z2415 63),(R Z6995 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z4779 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,Z5462,Z1822,Z1822⟩,⟨Z2482,(R Z7192 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4913 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1961,Z5674,Z1961,Z1961⟩,⟨Z2660,Z7417,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z398 1),Z4080,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z5039 u120 120),Z1388,Z1388⟩,⟨(R u57 Z2095 57),Z5797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2884,Z7720,Z2884,Z2884⟩⟩,⟨⟨(R Z677 u10 10),(R Z4359 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1695 65),(R (R Z5170 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2318 u61 61),(R Z6842 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,(R Z4821 u76 76),Z954,Z954⟩,⟨(R u44 Z1838 44),(R Z5500 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2535 121),(R Z7254 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z295,Z3830,Z295,Z295⟩,⟨(R u71 Z1165 71),Z4956,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z5705 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2683,Z7488,Z2683,Z2683⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4151 u20 20) u84 84),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R Z1473 u61 61),(R (R (R Z5070 u20 20) u84 84) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨(R u121 Z2956 121),(R Z7766 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4548,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,Z5227,Z1735,Z1735⟩,⟨(R u62 Z2351 62),Z6875,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3351⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3661,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u117 Z1053 117),(R Z4854 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1870 u108 108),Z5546,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2593,Z7301,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z325 71),Z3877,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z4993,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2022 71),Z5732,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2758 117),(R Z7578 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z545,(R (R Z4172 u20 20) u84 84),Z545,Z545⟩,⟨(R u63 Z1571 63),(R (R Z5127 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2240 u108 108),Z6752,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z758,Z4665,Z758,Z758⟩,⟨Z1759,Z5275,Z1759,Z1759⟩,⟨(R u126 Z2390 126),Z6953,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3388⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3713,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1087,(R Z4881 u76 76),Z1087,Z1087⟩,⟨Z1929,(R Z5584 u120 120),Z1929,Z1929⟩,⟨Z2635,(R Z7354 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z341 7),(R Z4002 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,Z5013,Z1352,Z1352⟩,⟨Z2058,(R Z5765 u120 120),Z2058,Z2058⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7637,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z635,Z4220,Z635,Z635⟩,⟨(R u96 Z1649 96),(R (R Z5149 u20 20) u84 84),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u44 Z2257 44),Z6787,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,Z5421,Z1793,Z1793⟩,⟨Z2431,Z7001,Z2431,Z2431⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z4803 u76 76),Z897,Z897⟩,⟨(R u44 Z1826 44),(R Z5470 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2495,Z7199,Z2495,Z2495⟩⟩,⟨⟨Z268,Z3780,Z268,Z268⟩,⟨Z1129,(R (R (R Z4918 u20 20) u84 84) u120 120),Z1129,Z1129⟩,⟨Z1966,Z5681,Z1966,Z1966⟩,⟨Z2664,Z7442,Z2664,Z2664⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4100,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1392,Z5045,Z1392,Z1392⟩,⟨(R u121 Z2119 121),(R Z5814 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2897,(R Z7742 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u74 Z683 74),Z4395,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1703 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2323,Z6850,Z2323,Z2323⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z4839 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7265,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3858,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z4963 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2706,Z7510,Z2706,Z2706⟩⟩,⟨⟨Z500,(R (R Z4156 u20 20) u84 84),Z500,Z500⟩,⟨Z1490,(R (R Z5097 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2207,Z6245,Z2207,Z2207⟩,⟨(R u121 Z2963 121),Z7776,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4568,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5233,Z1743,Z1743⟩,⟨(R u62 Z2360 62),Z6911,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3672,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R Z4860 u76 76),Z1060,Z1060⟩,⟨(R Z1897 u53 53),Z5552,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2602,Z7309,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z329 71),Z3881,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4997,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2032,Z5738,Z2032,Z2032⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7590 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4182 u20 20) u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u96 Z1582 96),(R (R Z5132 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u44 Z2245 44),Z6757,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u121 Z3046 121)⟩,⟨⟨Z780,(R Z4700 u120 120),Z780,Z780⟩,⟨Z1763,Z5283,Z1763,Z1763⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,Z3425⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3732,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,(R Z4887 u76 76),Z1098,Z1098⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨Z2643,(R Z7360 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z361 71),(R Z4020 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5018 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,(R Z5771 u120 120),Z2071,Z2071⟩,⟨Z2825,(R Z7650 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z647,Z4228,Z647,Z647⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u44 Z2261 44),Z6800,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z5445,Z1799,Z1799⟩,⟨Z2449,Z7016,Z2449,Z2449⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z5452,Z1815,Z1815⟩,⟨Z2454,Z7029,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1106,(R (R Z4904 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1950,Z5665,Z1950,Z1950⟩,⟨Z2649,Z7381,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4038 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1374,Z5029,Z1374,Z1374⟩,⟨(R Z2080 u120 120),(R Z5780 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z2834 63),Z7673,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z654,Z4248,Z654,Z654⟩,⟨Z1659,(R (R Z5160 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u44 Z2267 44),Z6818,(R u44 Z2267 44),(R u44 Z2267 44)⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z4814 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z5486,Z1831,Z1831⟩,⟨Z2504,Z7221,Z2504,Z2504⟩⟩,⟨⟨Z288,Z3789,Z288,Z288⟩,⟨(R u7 Z1141 7),Z4929,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,(R Z5690 u120 120),Z1973,Z1973⟩,⟨Z2669,Z7466,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4132 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5061 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u121 Z2128 121),(R Z5825 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z7749 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4488,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1720,(R (R Z5185 u20 20) u84 84),Z1720,Z1720⟩,⟨Z2339,Z6863,Z2339,Z2339⟩,Z3325⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3641,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1028,(R Z4844 u76 76),Z1028,Z1028⟩,⟨Z1860,Z5535,Z1860,Z1860⟩,⟨Z2560,Z7273,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z4970,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u71 Z2010 71),(R Z5722 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7533,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z519,(R (R Z4162 u20 20) u84 84),Z519,Z519⟩,⟨(R u62 Z1509 62),(R (R Z5106 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2233,Z6629,Z2233,Z2233⟩,⟨Z3018,Z7798,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z742 71),(R Z4611 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z5262,Z1751,Z1751⟩,⟨(R u62 Z2368 62),Z6920,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z4868 u76 76),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5564,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2611 u122 122),Z7332,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,(R Z3976 u76 76),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2044,(R Z5750 u120 120),Z2044,Z2044⟩,⟨(R u62 Z2786 62),(R Z7596 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z621,Z4208,Z621,Z621⟩,⟨(R Z1605 u127 127),(R (R Z5140 u20 20) u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u44 Z2250 44),Z6768,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u96 Z794 96),(R Z4741 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1776,Z5296,Z1776,Z1776⟩,⟨(R u63 Z2409 63),Z6990,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z4776 u76 76),Z859,Z859⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨Z2463,Z7181,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R (R Z4910 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨Z2656,Z7390,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z370 71),Z4054,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5034,Z1384,Z1384⟩,⟨(R u57 Z2086 57),(R Z5793 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2863 117),Z7706,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z667,Z4340,Z667,Z667⟩,⟨(R u65 Z1689 65),(R (R Z5166 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2308,Z6833,Z2308,Z2308⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z4818 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1835 44),Z5494,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z2509 57),Z7242,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R u71 Z1158 71),Z4952,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨Z2677,Z7476,Z2677,Z2677⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4147 u20 20) u84 84),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1469 u61 61),(R (R Z5066 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u74 Z2171 74),Z5841,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u57 Z2947 57),(R Z7754 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4530,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,(R Z5219 u120 120),Z1729,Z1729⟩,⟨(R Z2346 u125 125),Z6869,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1048 u53 53),(R Z4850 u76 76),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1867,Z5542,Z1867,Z1867⟩,⟨Z2584,Z7282,Z2584,Z2584⟩⟩,⟨⟨(R u71 Z321 71),Z3874,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1210 96),Z4977,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u71 Z2018 71),Z5727,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2749 117),Z7552,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4168 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1565,(R (R Z5110 u20 20) u84 84),Z1565,Z1565⟩,⟨(R Z2237 u108 108),Z6748,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3022 57),Z7824,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4639 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z5270,Z1755,Z1755⟩,⟨(R u126 Z2384 126),Z6940,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3384⟩⟩,⟨⟨⟨Z163,Z3708,Z163,Z163⟩,⟨Z1082,(R (R Z4873 u76 76) u120 120),Z1082,Z1082⟩,⟨Z1924,Z5570,Z1924,Z1924⟩,⟨Z2623,Z7341,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z338 7),(R Z3984 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5009 u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2055,Z5761,Z2055,Z2055⟩,⟨(R u62 Z2792 62),Z7613,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z629,Z4216,Z629,Z629⟩,⟨(R u96 Z1640 96),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u44 Z2254 44),Z6777,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3106⟩,⟨⟨(R u96 Z804 96),(R Z4749 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1788,(R Z5304 u120 120),Z1788,Z1788⟩,⟨Z2423,(R Z6996 u28 28),Z2423,Z2423⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4781 u76 76) u120 120),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u44 Z1823 44),Z5465,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2488,Z7195,Z2488,Z2488⟩⟩,⟨⟨Z247,Z3775,Z247,Z247⟩,⟨(R Z1126 u94 94),(R (R Z4914 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,(R Z5677 u120 120),Z1962,Z1962⟩,⟨Z2661,Z7418,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z405 1),Z4084,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1389,Z5040,Z1389,Z1389⟩,⟨(R u121 Z2112 121),(R Z5799 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,(R Z7735 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z678 u10 10),Z4362,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1698 65),(R (R Z5172 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2319 u61 61),(R Z6843 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨Z956,(R (R Z4823 u76 76) u120 120),Z956,Z956⟩,⟨Z1845,Z5522,Z1845,Z1845⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7255 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z296,Z3833,Z296,Z296⟩,⟨(R u71 Z1167 71),Z4958,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z5708,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2694,(R Z7491 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4152 u20 20) u84 84),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1484,(R (R Z5071 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u44 Z2194 44),(R Z5860 u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z2957 121),(R Z7767 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4556,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,Z5228,Z1739,Z1739⟩,⟨(R u62 Z2354 62),Z6876,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z4856 u76 76) u120 120),Z1054,Z1054⟩,⟨Z1871,(R Z5548 u120 120),Z1871,Z1871⟩,⟨Z2596,Z7304,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z3878,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4994,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2023 71),Z5733,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2761 117),Z7582,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z551,(R (R (R Z4178 u20 20) u84 84) u120 120),Z551,Z551⟩,⟨(R Z1574 u32 32),(R (R Z5128 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,(R u57 Z3032 57)⟩,⟨⟨Z759,Z4668,Z759,Z759⟩,⟨Z1760,Z5277,Z1760,Z1760⟩,⟨(R u126 Z2391 126),Z6957,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3390⟩⟩,⟨⟨⟨Z180,Z3725,Z180,Z180⟩,⟨Z1088,(R Z4883 u76 76),Z1088,Z1088⟩,⟨Z1931,Z5653,Z1931,Z1931⟩,⟨Z2638,(R Z7356 u28 28),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z342 7),(R Z4004 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1353,Z5014,Z1353,Z1353⟩,⟨Z2061,Z5766,Z2061,Z2061⟩,⟨(R u126 Z2815 126),Z7641,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z641,Z4223,Z641,Z641⟩,⟨(R u96 Z1650 96),(R (R Z5150 u20 20) u84 84),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u44 Z2258 44),Z6791,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5424,Z1794,Z1794⟩,⟨Z2432,Z7003,Z2432,Z2432⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z899 90),(R Z4804 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u44 Z1827 44),Z5471,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2500,Z7200,Z2500,Z2500⟩⟩,⟨⟨Z269,Z3782,Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,(R Z5684 u120 120),Z1968,Z1968⟩,⟨Z2665,(R Z7447 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4111 u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5048 u120 120),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u121 Z2121 121),Z5817,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2899 u64 64),(R Z7743 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4411 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1704 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2325,Z6856,Z2325,Z2325⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4840 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,(R Z5529 u120 120),Z1851,Z1851⟩,⟨(R u121 Z2547 121),Z7266,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3859,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z4964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2713 u120 120),Z7513,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z503,(R (R Z4157 u20 20) u84 84),Z503,Z503⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5099 u20 20) u84 84) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2226,Z6281,Z2226,Z2226⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7782,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4579 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z5248,Z1744,Z1744⟩,⟨(R u62 Z2362 62),Z6912,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4861 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1899,Z5557,Z1899,Z1899⟩,⟨Z2605,Z7314,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),Z3882,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),(R Z4999 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,(R Z5740 u120 120),Z2033,Z2033⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7591 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z599,(R (R Z4183 u20 20) u84 84),Z599,Z599⟩,⟨(R u96 Z1584 96),(R (R Z5133 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u44 Z2246 44),Z6758,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z782 u32 32),Z4704,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1764,Z5285,Z1764,Z1764⟩,⟨Z2402,Z6976,Z2402,Z2402⟩,Z3427⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3733,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1101,(R Z4889 u76 76),Z1101,Z1101⟩,⟨Z1942,(R Z5660 u120 120),Z1942,Z1942⟩,⟨Z2644,Z7364,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z362 71),(R Z4022 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),Z5019,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2074,Z5772,Z2074,Z2074⟩,⟨(R u63 Z2830 63),(R Z7651 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z649,Z4231,Z649,Z649⟩,⟨(R u96 (R Z1654 u94 94) 96),(R (R Z5155 u20 20) u84 84),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u44 Z2262 44),Z6804,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z5446,Z1802,Z1802⟩,⟨(R Z2450 u127 127),Z7020,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3475⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33501 ok33501)
