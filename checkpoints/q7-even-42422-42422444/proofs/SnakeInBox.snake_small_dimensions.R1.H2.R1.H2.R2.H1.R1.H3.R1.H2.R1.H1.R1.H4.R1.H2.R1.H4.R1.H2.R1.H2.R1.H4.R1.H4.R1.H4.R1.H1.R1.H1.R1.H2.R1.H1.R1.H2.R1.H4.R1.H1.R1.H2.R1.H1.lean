import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s21220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109964048269376) (lf 90117) (lf 90117)) (node (lf 11879702695) (lf 8265096213702441074752) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769417) (lf 999917870841004068) (lf 66526963769417) (lf 66526963769417)) (lf 3244315)) (node (node (lf 86321394720901) (lf 1035913683047612444) (lf 86321394720901) (lf 86321394720901)) (node (lf 17248559281) (lf 9150593979034708475980) (lf 17248559281) (lf 17248559281)) (lf 123710025179297) (lf 3490145)) (node (node (lf 118209782145171) (lf 963864884028997672) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933166964805) (lf 675614716265152520) (lf 48933166964805) (lf 48933166964805)) (lf 130307900137643) (lf 14227767307)) (node (node (lf 2886000675) (lf 9150485875051465343020) (lf 2886000675) (lf 2886000675)) (node (lf 12396576851988690042896) (lf 972854491231846412) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974903) (lf 1026932874287022156))) (node (node (node (lf 1335435) (lf 126457259802696) (lf 1335435) (lf 1335435)) (node (lf 12953460909) (lf 8634085138372831739968) (lf 12953460909) (lf 12953460909)) (node (lf 12765570287955625001034) (lf 7231979457584931782704) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309867)) (node (node (lf 1187979) (lf 8265006121918684200988) (lf 1187979) (lf 1187979)) (node (lf 8338874188302428700867) (lf 9150593983432754987092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15772475619) (lf 3285391)) (node (node (lf 10478164998020239958042) (lf 105559156588584) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 99739700883462732043010058) (lf 891787497707962376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726061) (lf 85764591550475)) (node (node (lf 127005875298467) (lf 963864884297777196) (lf 127005875298467) (lf 127005875298467)) (node (lf 51133264076869) (lf 999881586956861462) (lf 51133264076869) (lf 51133264076869)) (lf 17249018073) (lf 1035951068658057312))) (node (node (node (lf 13221601413) (lf 128657088397396) (lf 13221601413) (lf 13221601413)) (node (lf 2040001) (lf 8412670170690432434248) (lf 2040001) (lf 2040001)) (node (lf 15101305045) (lf 7453376426261984362564) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 3288473613) (lf 8486421093999130017820) (lf 3288473613) (lf 3288473613)) (node (lf 117111747322053) (lf 9150639020528540401750) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3375485)) (node (node (lf 6375612447) (lf 1053958868151468072) (lf 6375612447) (lf 6375612447)) (node (lf 100344827939109294114947140) (lf 7305766411889671651336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131407411994831) (lf 954857684640038923)) (node (node (lf 11611234467) (lf 9150620983040286703660) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 747685501624156192) (lf 52232775721031) (lf 52232775721031)) (lf 17249018081) (lf 128653330300956))) (node (node (node (lf 109960357789828) (lf 136354475212896) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953575583) (lf 8412670172889455689804) (lf 12953575583) (lf 12953575583)) (node (lf 123160269340878) (lf 1071975465952673872) (lf 123160269340878) (lf 123160269340878)) (lf 3391829)) (node (node (lf 1269907) (lf 1026906483659063324) (lf 1269907) (lf 1269907)) (node (lf 56630687899719) (lf 747674511809495052) (lf 56630687899719) (lf 56630687899719)) (lf 16711999717) (lf 117656804573195)) (node (node (lf 53328528793629) (lf 8633895976193365557292) (lf 53328528793629) (lf 53328528793629)) (node (lf 6376005711) (lf 972852292208951304) (lf 6376005711) (lf 6376005711)) (lf 679987) (lf 1053947873035026443)) (node (node (lf 90673421238059478307602444) (lf 900825484630753344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076798002144061571270) (lf 8781623044573571514400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178765) (lf 105564659515436)))) (node (node (node (node (lf 286739) (lf 12885639232) (lf 286739) (lf 286739)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509769) (lf 882796791798988838) (lf 123709622509769) (lf 123709622509769)) (lf 3490077)) (node (node (lf 95118293049477) (lf 774704903854850076) (lf 95118293049477) (lf 95118293049477)) (node (lf 5033746499) (lf 963886874530332756) (lf 5033746499) (lf 5033746499)) (lf 1013431976714764448) (lf 3424613)) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 48933166964745) (lf 7969687068957837836296) (lf 48933166964745) (lf 48933166964745)) (lf 1062978719843958954) (lf 15033491552)) (node (node (lf 15235080355) (lf 8265060173910305767468) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 7231916387398939181068) (lf 6107603027) (lf 6107603027)) (lf 16712130743) (lf 116554273030155))) (node (node (node (lf 1597603) (lf 117661435084876) (lf 1597603) (lf 1597603)) (node (lf 1499191) (lf 9150620994035402981440) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 7969876242132420296752) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522861)) (node (node (lf 1695889) (lf 7527172387765978988572) (lf 1695889) (lf 1695889)) (node (lf 55530505183301) (lf 9150621005030519259220) (lf 55530505183301) (lf 55530505183301)) (lf 15772442787) (lf 3359091)) (node (node (lf 121506840682651) (lf 963880277192015912) (lf 121506840682651) (lf 121506840682651)) (node (lf 129206509461699) (lf 7231871349203642138632) (lf 129206509461699) (lf 129206509461699)) (lf 15906676941) (lf 954848888546885643)) (node (node (lf 1035927981531652230) (lf 8634040091381441675308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12544308438262509879364) (lf 882787995705966614) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 761917) (lf 10469310492))) (node (node (node (lf 188423) (lf 125358687682646) (lf 188423) (lf 188423)) (node (lf 1556634) (lf 8265105225299742343240) (lf 1556634) (lf 1556634)) (node (lf 14832803997) (lf 8781541999571487998020) (lf 14832803997) (lf 14832803997)) (lf 3227973)) (node (node (lf 5435957257) (lf 954848888949997596) (lf 5435957257) (lf 5435957257)) (node (lf 117111478853765) (lf 1117015860944044122) (lf 117111478853765) (lf 117111478853765)) (lf 15504007367) (lf 3473789)) (node (node (lf 6375596055) (lf 125351037190184) (lf 6375596055) (lf 6375596055)) (node (lf 121509793849541) (lf 7305793433487435923464) (lf 121509793849541) (lf 121509793849541)) (lf 2105583) (lf 1116987274916986924)) (node (node (lf 15771984035) (lf 8633995060882726027318) (lf 15771984035) (lf 15771984035)) (node (lf 52232641372183) (lf 8191102054232423186464) (lf 52232641372183) (lf 52232641372183)) (lf 17248821441) (lf 12885426216))) (node (node (node (lf 106507) (lf 128658296356966) (lf 106507) (lf 106507)) (node (lf 1581121) (lf 963882476483821644) (lf 1581121) (lf 1581121)) (lf 122609909481630) (lf 3359063)) (node (node (lf 14161240211) (lf 8412724189696705167388) (lf 14161240211) (lf 14161240211)) (node (lf 118210990497987) (lf 5682227753418909384712) (lf 118210990497987) (lf 118210990497987)) (lf 16711999689) (lf 1105960)) (node (node (lf 10625756967207516225552) (lf 7896071249239915102252) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7449731143) (lf 8781623031379431981064) (lf 7449731143) (lf 7449731143)) (lf 1859795) (lf 954873077803057163)) (node (node (lf 1062946280693907596) (lf 8633977051981774651456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061472918) (lf 972870983906312228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293453) (lf 117659287601196)))) (node (node (node (node (lf 1106053) (lf 128655746220096) (lf 1106053) (lf 1106053)) (node (lf 35737416605737) (lf 8634040102376557953088) (lf 35737416605737) (lf 35737416605737)) (node (lf 136903762026697) (lf 8191246172719034187814) (lf 136903762026697) (lf 136903762026697)) (lf 3195173)) (node (node (lf 6346382602072256233604) (lf 8633850931400998748188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 13624713411) (lf 1008922871206723668) (lf 13624713411) (lf 13624713411)) (lf 1859683) (lf 3408231)) (node (node (lf 10671595675) (lf 100061598367784) (lf 10671595675) (lf 10671595675)) (node (lf 48933703852041) (lf 6493974564656153624584) (lf 48933703852041) (lf 48933703852041)) (lf 7315742797) (lf 15301640203)) (node (node (lf 55528357437477) (lf 9150503889449974857772) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107586579) (lf 7969786150348663422988) (lf 6107586579) (lf 6107586579)) (lf 1117028512710705334) (lf 1008923973335646294))) (node (node (node (lf 4630585349) (lf 126457528238156) (lf 4630585349) (lf 4630585349)) (node (lf 12819292327) (lf 918844281186779208) (lf 12819292327) (lf 12819292327)) (node (lf 6241869901) (lf 8191327243009885143088) (lf 6241869901) (lf 6241869901)) (lf 3326257)) (node (node (lf 1433735) (lf 8486403079600620503068) (lf 1433735) (lf 1433735)) (node (lf 55531042021381) (lf 1035945568885227606) (lf 55531042021381) (lf 55531042021381)) (lf 13134604257418382426180) (lf 3408249)) (node (node (lf 10805813389) (lf 112156226453544) (lf 10805813389) (lf 10805813389)) (node (lf 1053954476615417994) (lf 8191102041038283653128) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449960551) (lf 1026906483658555403)) (node (node (lf 26940786647049) (lf 1053936877918961708) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832804051) (lf 8191246163922941165590) (lf 14832804051) (lf 14832804051)) (lf 1941725) (lf 109961632350236))) (node (node (node (lf 1237127) (lf 15033172058) (lf 1237127) (lf 1237127)) (node (lf 4362575901) (lf 8634085142770878251080) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 8191327254005001420868) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 10805715085) (lf 8634031075386093895708) (lf 10805715085) (lf 10805715085)) (node (lf 125908377182341) (lf 1053968763756265562) (lf 125908377182341) (lf 125908377182341)) (lf 16577781959) (lf 3383707)) (node (node (lf 14966595743) (lf 1026943867054456872) (lf 14966595743) (lf 14966595743)) (node (lf 1062970472097464516) (lf 8191237149027105013768) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2105521) (lf 900825487650652224)) (node (node (lf 26941055131661) (lf 8486457137089800208438) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748119) (lf 7969876233336327274528) (lf 119311441748119) (lf 119311441748119)) (lf 3260675) (lf 14362001448))) (node (node (node (lf 1155211) (lf 819740897712603164) (lf 1155211) (lf 1155211)) (node (lf 1441187619047702560) (lf 1008918473160212556) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 53332555735073) (lf 3440987)) (node (node (lf 14295474309) (lf 8486529180390187106332) (lf 14295474309) (lf 14295474309)) (node (lf 127008023109831) (lf 7305541231908302716936) (lf 127008023109831) (lf 127008023109831)) (lf 136354878750920) (lf 11543085067)) (node (node (lf 123708011454621) (lf 8486367059599694495788) (lf 123708011454621) (lf 123708011454621)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (lf 958549) (lf 1026930675263766600)) (node (node (lf 3288719403) (lf 918839883140268096) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603593) (lf 891820483057057828) (lf 48934106603593) (lf 48934106603593)) (lf 3260687) (lf 126455380754476)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (node (lf 11215908654132681310224) (lf 1053947873035239488) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117015867454570696) (lf 8191327237512327004198) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3309863)) (node (node (lf 139275) (lf 7527136358968959959068) (lf 139275) (lf 139275)) (node (lf 14161600707) (lf 1117009263874228308) (lf 14161600707) (lf 14161600707)) (lf 15504023779) (lf 3441003)) (node (node (lf 1286173) (lf 1116992771199516712) (lf 1286173) (lf 1286173)) (node (lf 13490495625) (lf 7969714090555602108424) (lf 13490495625) (lf 13490495625)) (lf 7315497005) (lf 16643981319)) (node (node (lf 88858040197222780681601030) (lf 8412670155297269645356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 891789697402585100) (lf 14430134467) (lf 14430134467)) (lf 1693419988264583256) (lf 128649974726663))) (node (node (node (lf 9463472261) (lf 14227816532) (lf 9463472261) (lf 9463472261)) (node (lf 16577388695) (lf 9150503904843137646664) (lf 16577388695) (lf 16577388695)) (node (lf 6510321693) (lf 7969876249829001691198) (lf 6510321693) (lf 6510321693)) (lf 3375425)) (node (node (lf 1695919) (lf 7896125283639350624284) (lf 1695919) (lf 1695919)) (node (lf 117111478853827) (lf 8486511197877514797142) (lf 117111478853827) (lf 117111478853827)) (lf 15906676963) (lf 3506553)) (node (node (lf 1302559) (lf 963886874261880872) (lf 1302559) (lf 1302559)) (node (lf 59928820162635) (lf 7305703361494888349704) (lf 59928820162635) (lf 59928820162635)) (lf 16040943847) (lf 117656804573224)) (node (node (lf 58826892337187) (lf 8634085127377715462188) (lf 58826892337187) (lf 58826892337187)) (node (lf 14564368581) (lf 8781623039076013375510) (lf 14564368581) (lf 14564368581)) (lf 210014640652350) (lf 10469720092))) (node (node (node (lf 9740205138888510980100) (lf 16643981402) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362592311) (lf 9150639012831959007304) (lf 4362592311) (lf 4362592311)) (node (lf 6376087639) (lf 1071965570347958342) (lf 6376087639) (lf 6376087639)) (lf 3490125)) (node (node (lf 11879587985) (lf 8412679153700431380508) (lf 11879587985) (lf 11879587985)) (node (lf 8412670170696942895236) (lf 8634103170363527299168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 127008828350631) (lf 3506559)) (node (node (lf 12819095703) (lf 1117021358502264872) (lf 12819095703) (lf 12819095703)) (node (lf 8707854107422429315212) (lf 8191246156226359771144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974947) (lf 105562176700480)) (node (node (lf 90671650296583557193433100) (lf 8412724203990356328502) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 135804250415255) (lf 8781541979780278698016) (lf 135804250415255) (lf 135804250415255)) (lf 3383707) (lf 15435874344))) (node (node (node (lf 1155085) (lf 954848888546983964) (lf 1155085) (lf 1155085)) (node (lf 12953575601) (lf 1117004865827717196) (lf 12953575601) (lf 12953575601)) (lf 12986944728738332016672) (lf 3342687)) (node (node (lf 10256632915856606773254) (lf 819749693805658152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8486466157489772093574) (lf 5903633718300100444168) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13355938164705535475786) (lf 13422878792)) (node (node (lf 1008911880453079184) (lf 900814489514475564) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 53331750412361) (lf 7453178237092054122508) (lf 53331750412361) (lf 53331750412361)) (lf 8121147479) (lf 1117002667811340360)) (node (node (lf 4228243495) (lf 8633995066380284166208) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 972886377069330468) (lf 66526426882121) (lf 66526426882121)) (lf 3227927) (lf 112162400469046))))) (node (node (node (node (node (lf 155653) (lf 112163071557696) (lf 155653) (lf 155653)) (node (lf 12819243183) (lf 8412670166292385923136) (lf 12819243183) (lf 12819243183)) (node (lf 123709622509781) (lf 7305703377987562766374) (lf 123709622509781) (lf 123709622509781)) (lf 3277083)) (node (node (lf 95117487743109) (lf 7379472334386467536924) (lf 95117487743109) (lf 95117487743109)) (node (lf 1153027620231053472) (lf 8486529206778466173004) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 123709890961569) (lf 3514795)) (node (node (lf 819742003734659206) (lf 94564040146984) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 40136939708425) (lf 7969669054559328321544) (lf 40136939708425) (lf 40136939708425)) (lf 1071986469458690250) (lf 14362402902)) (node (node (lf 3422871587) (lf 7822338316140471222316) (lf 3422871587) (lf 3422871587)) (node (lf 12396644407632502292496) (lf 6494019602851450667020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798679) (lf 1026932871938015243))) (node (node (node (lf 1597579) (lf 128656283091016) (lf 1597579) (lf 1597579)) (node (lf 11879686289) (lf 9150593972437638709312) (lf 11879686289) (lf 11879686289)) (node (lf 12765570287955625000986) (lf 7969849220534656024624) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326251)) (node (node (lf 1187975) (lf 8412580074508629049372) (lf 1187975) (lf 1187975)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (lf 15504007363) (lf 3309935)) (node (node (lf 85837127663781805736280076) (lf 1008911876090232872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113813212455107) (lf 74772159692808) (lf 113813212455107) (lf 113813212455107)) (lf 1941733) (lf 774704900767711243)) (node (node (lf 819750800901554310) (lf 8265105209906579554348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726248130400632900) (lf 7305703369191469744150) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2040025) (lf 1053965465221333003))) (node (node (node (lf 1613957) (lf 136353669906516) (lf 1613957) (lf 1613957)) (node (lf 16644571318) (lf 8634031099575349706824) (lf 16644571318) (lf 16644571318)) (node (lf 15101305037) (lf 891820483728162884) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 5435957261) (lf 8633995046589074866204) (lf 5435957261) (lf 5435957261)) (node (lf 125907840344261) (lf 1026943867054456922) (lf 125907840344261) (lf 125907840344261)) (lf 61029808136231) (lf 3391869)) (node (node (lf 2080595991) (lf 1117009263874179112) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939109294114947084) (lf 855758701360300040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1076488969238724782) (lf 94564040146951)) (node (node (lf 129204227498147) (lf 9150638997438796218412) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 792721498568949792) (lf 52232775720983) (lf 52232775720983)) (lf 17249018049) (lf 136349911810076))) (node (node (node (lf 109960827576454) (lf 126459138850916) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819292335) (lf 8486457149184428113996) (lf 12819292335) (lf 12819292335)) (node (lf 123160269340830) (lf 8781650096957661364312) (lf 123160269340830) (lf 123160269340830)) (lf 3424597)) (node (node (lf 1728659) (lf 1035913683048022044) (lf 1728659) (lf 1728659)) (node (lf 98530627489893313900199942) (lf 999876090942701580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504023753) (lf 123154362793995)) (node (node (lf 53330676293661) (lf 7379562415175108132908) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449747535) (lf 999873890375827464) (lf 7449747535) (lf 7449747535)) (lf 13651122103079349665842) (lf 918844284206678088)) (node (node (lf 97318390292621) (lf 8265042170506912530496) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 891803990382395428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195149) (lf 109962706092076)))) (node (node (node (node (lf 548883) (lf 123158187999296) (lf 548883) (lf 548883)) (node (lf 12819226791) (lf 963875879414054976) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930391) (lf 7969876236634862157862) (lf 136904298930391) (lf 136904298930391)) (lf 3522845)) (node (node (lf 112710479093893) (lf 8264916049926136627228) (lf 112710479093893) (lf 112710479093893)) (node (lf 5570617411) (lf 8265105231896812109908) (lf 5570617411) (lf 5570617411)) (lf 1153045214564941984) (lf 3457381)) (node (node (lf 50029859676187) (lf 900819985864507432) (lf 50029859676187) (lf 50029859676187)) (node (lf 48933703852101) (lf 8191047997842755108872) (lf 48933703852101) (lf 48933703852101)) (lf 1071985919098699946) (lf 15033171979)) (node (node (lf 15235113123) (lf 8412634126500250615852) (lf 15235113123) (lf 15235113123)) (node (lf 5704933443) (lf 7305703363693911605260) (lf 5704933443) (lf 5704933443)) (lf 16577781975) (lf 1026937272333533268))) (node (node (node (lf 7158066364012550996100) (lf 13690945612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239992635415) (lf 9150639008433912496192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 891809488611885104) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 1433739) (lf 7822320292945868685340) (lf 1433739) (lf 1433739)) (node (lf 55531042054213) (lf 9150639019429028773972) (lf 55531042054213) (lf 55531042054213)) (lf 8634112179769926238370) (lf 3391859)) (node (node (lf 10537361549) (lf 1026930672914726952) (lf 10537361549) (lf 10537361549)) (node (lf 927853687049044106) (lf 7305658325498614562824) (lf 927853687049044106) (lf 927853687049044106)) (lf 15906676909) (lf 963856087935844363)) (node (node (lf 26940786663461) (lf 1008900880974168108) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308438262711230532) (lf 7969876227838769135638) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1711431637323710524) (lf 94568469331996))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (node (lf 12752076954) (lf 8634040106774604464200) (lf 12752076954) (lf 12752076954)) (node (lf 14832738461) (lf 972885277557784644) (lf 14832738461) (lf 14832738461)) (lf 3162439)) (node (node (lf 5436088337) (lf 8265096193911231774748) (lf 5436088337) (lf 5436088337)) (node (lf 125908377247941) (lf 1035953265466703962) (lf 125908377247941) (lf 125908377247941)) (lf 15504007335) (lf 3506557)) (node (node (lf 10805829787) (lf 126450683035688) (lf 10805829787) (lf 10805829787)) (node (lf 130305886871749) (lf 7453367386077380771848) (lf 130305886871749) (lf 130305886871749)) (lf 1958065) (lf 954863182198259723)) (node (node (lf 8633859947400709554314) (lf 7896161326730020814902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 103367511432038939215151174) (lf 7969786161343779700768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075) (lf 13422362664))) (node (node (node (lf 221195) (lf 136354877866086) (lf 221195) (lf 221195)) (node (lf 35738356260897) (lf 8412679180088710447180) (lf 35738356260897) (lf 35738356260897)) (lf 1843297) (lf 3408215)) (node (node (lf 1286291) (lf 8486511165991677591580) (lf 1286291) (lf 1286291)) (node (lf 118211393167559) (lf 630578717038575624) (lf 118211393167559) (lf 118211393167559)) (lf 2040037) (lf 327691)) (node (node (lf 123705863954589) (lf 864785692495446060) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893198023) (lf 8781650052977196253192) (lf 13893198023) (lf 13893198023)) (lf 16510632146) (lf 963880280480464968)) (node (node (lf 129753983303820) (lf 9150485886046581620800) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 891809487940616228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383) (lf 11543461932)))) (node (node (node (node (lf 1204357) (lf 136352327729216) (lf 1204357) (lf 1204357)) (node (lf 26941055115281) (lf 1008911876090445888) (lf 26941055115281) (lf 26941055115281)) (node (lf 136904298930377) (lf 8781541983078813581350) (lf 136904298930377) (lf 136904298930377)) (lf 3162407)) (node (node (lf 7526974222789667537028) (lf 819740900128636956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 14161584323) (lf 1026937269984641108) (lf 14161584323) (lf 14161584323)) (lf 6913040483) (lf 3457383)) (node (node (lf 10537361555) (lf 1008906378532012072) (lf 10537361555) (lf 10537361555)) (node (lf 13490512069) (lf 7231844327605877866504) (lf 13490512069) (lf 13490512069)) (lf 7315742765) (lf 15436144742)) (node (node (lf 10773096719422698307588) (lf 7896161321232462676012) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430150867) (lf 7305793435686459179020) (lf 14430150867) (lf 14430150867)) (lf 2039929) (lf 1053959967663112203))) (node (node (node (lf 2483134469) (lf 128656551526476) (lf 2483134469) (lf 2483134469)) (node (lf 12819292311) (lf 8265060189303468556360) (lf 12819292311) (lf 12819292311)) (node (lf 6241869853) (lf 8781623053369664536624) (lf 6241869853) (lf 6241869853)) (lf 3244349)) (node (node (lf 1695879) (lf 8633977032190565351452) (lf 1695879) (lf 1695879)) (node (lf 97926090784102505085681668) (lf 1053959967663145046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 13134604257418382426148) (lf 3424633)) (node (node (lf 14832378013) (lf 1008918473160097832) (lf 14832378013) (lf 14832378013)) (node (lf 1053955576127045770) (lf 7231889363602151653384) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 7449927759) (lf 1026906486276390940)) (node (node (lf 1333091880732491784) (lf 1116987273641672748) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916741) (lf 8781541974282720559126) (lf 14295916741) (lf 14295916741)) (lf 17181802716) (lf 112160655638556))) (node (node (node (lf 1368199) (lf 15301640282) (lf 1368199) (lf 1368199)) (node (lf 4094009373) (lf 9150593976835685220424) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 8781560015069509140550) (lf 6510338139) (lf 6510338139)) (lf 3244363)) (node (node (lf 11879456909) (lf 9150539909450900865052) (lf 11879456909) (lf 11879456909)) (node (lf 8412670172896167502018) (lf 1117019159478976602) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781927) (lf 3408255)) (node (node (lf 10671579287) (lf 1053965465221333032) (lf 10671579287) (lf 10671579287)) (node (lf 990904631520952460) (lf 8781532959386884407304) (lf 990904631520952460) (lf 990904631520952460)) (lf 140753462198448) (lf 900825483422728203)) (node (node (lf 33538124898341) (lf 8634031089679745056822) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804653084887) (lf 891800692518862880) (lf 135804653084887) (lf 135804653084887)) (lf 3318163) (lf 737320))) (node (node (node (lf 1269899) (lf 864776894657396764) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779502624) (lf 1026932871938129996) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 53332287299617) (lf 3473755)) (node (node (lf 1745053) (lf 8634103132980131954716) (lf 1745053) (lf 1745053)) (node (lf 7896134315035445444742) (lf 630578719991365640) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1925227) (lf 12214919222)) (node (node (lf 864779649745649808) (lf 8633941012189639344172) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 16040714439) (lf 6493947545257412608012) (lf 16040714439) (lf 16040714439)) (lf 2023543) (lf 1035937874518523976)) (node (node (lf 3288719399) (lf 8265060184905422045248) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 107757508788260) (lf 66526426882133) (lf 66526426882133)) (lf 3293455) (lf 128654404042796)))) (node (node (node (node (lf 1335431) (lf 13422510152) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 1116998268757950528) (lf 11879702701) (lf 11879702701)) (node (lf 1117015867454554312) (lf 8781623047872106397734) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326247)) (node (node (lf 253963) (lf 7822284264148849655836) (lf 253963) (lf 253963)) (node (lf 15235342531) (lf 8412724220483030745172) (lf 15235342531) (lf 15235342531)) (lf 15772459235) (lf 3457387)) (node (node (lf 18143888236557) (lf 900825483422728232) (lf 18143888236557) (lf 18143888236557)) (node (lf 972888033719779464) (lf 8191075019440519381000) (lf 972888033719779464) (lf 972888033719779464)) (lf 1941739) (lf 16644104312)) (node (node (lf 88859811084653856798556166) (lf 8486457131592242069548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 7969885229540465754124) (lf 14430134419) (lf 14430134419)) (lf 206716307144792) (lf 128649974726667))) (node (node (node (lf 1122437) (lf 123159530176596) (lf 1122437) (lf 1122437)) (node (lf 1107989974220062870) (lf 7896161336625625464904) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 8781532989073698357310) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 7600842271574581133446) (lf 918820091930968092) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 117111747289283) (lf 8634085150467459645526) (lf 117111747289283) (lf 117111747289283)) (lf 15369789637) (lf 3539321)) (node (node (lf 2214846491) (lf 116554273030184) (lf 2214846491) (lf 2214846491)) (node (lf 51132458688581) (lf 792708306576998408) (lf 51132458688581) (lf 51132458688581)) (lf 16040943823) (lf 123154362794024)) (node (node (lf 90068884478223274941366282) (lf 9150593961442522431532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832804037) (lf 7305793443383040573466) (lf 14832804037) (lf 14832804037)) (lf 210014640521278) (lf 123155772080156))) (node (node (node (lf 79791760605864921497911300) (lf 125359358771296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362592303) (lf 7896161338824648720460) (lf 4362592303) (lf 4362592303)) (node (lf 105784551419033653416149022) (lf 8191327255104513048646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178833)) (node (node (lf 792721505079361672) (lf 8486466129995403804700) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8412670172895966150788) (lf 9150621011627589025888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 135805726941383) (lf 3539327)) (node (node (lf 14966579351) (lf 7527091331768779194412) (lf 14966579351) (lf 14966579351)) (node (lf 1062970472097415308) (lf 8781541966586139164680) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 974931) (lf 105559156588555)) (node (node (lf 90673421238059478307651620) (lf 8486511180285328752694) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609976631495) (lf 972865486348484640) (lf 122609976631495) (lf 122609976631495)) (lf 3178761) (lf 15704342568))) (node (node (node (lf 42334217805837) (lf 85767947091996) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953575585) (lf 8412724216084984234060) (lf 12953575585) (lf 12953575585)) (lf 12986944727638820388896) (lf 3375457)) (node (node (lf 10256777031044682629126) (lf 900814488306286632) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8486466157489704943750) (lf 6493929528659879837704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13355938164705535475754) (lf 13691314252)) (node (node (lf 1008911880453062800) (lf 8265042159511796252716) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 53331750395977) (lf 7969687071156861091852) (lf 53331750395977) (lf 53331750395977)) (lf 8121147447) (lf 954875280248963148)) (node (node (lf 7449468967) (lf 9150503900445091135552) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 999907975236206628) (lf 53332287332425) (lf 53332287332425)) (lf 3277079) (lf 12214550582))))) (node (node (node (node (node (lf 286725) (lf 116561118134336) (lf 286725) (lf 286725)) (node (lf 11745452199) (lf 8486457142587358347328) (lf 11745452199) (lf 11745452199)) (node (lf 119311441764553) (lf 7969786164642314584102) (lf 119311441764553) (lf 119311441764553)) (lf 3375389)) (node (node (lf 95118293082253) (lf 7527046286976412385308) (lf 95118293082253) (lf 95118293082253)) (node (lf 4765294659) (lf 8634103159368411021388) (lf 4765294659) (lf 4765294659)) (lf 141302345441441) (lf 3375461)) (node (node (lf 963857191810515078) (lf 1008900880973791272) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 48933703852103) (lf 8191029983444245594120) (lf 48933703852103) (lf 48933703852103)) (lf 1071986469458690218) (lf 1106010)) (node (node (lf 6644097059) (lf 7896125292435443646508) (lf 6644097059) (lf 6644097059)) (node (lf 1728595) (lf 7453250294686092181516) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 1053954470104891403))) (node (node (node (lf 1335443) (lf 136352864600136) (lf 1335443) (lf 1335443)) (node (lf 12953460881) (lf 8634103152771341254720) (lf 12953460881) (lf 12953460881)) (node (lf 12765570287955624935450) (lf 7305793455477668479024) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3391789)) (node (node (lf 1302673) (lf 8486367050803601473564) (lf 1302673) (lf 1302673)) (node (lf 55530505150531) (lf 8634103163766457532500) (lf 55530505150531) (lf 55530505150531)) (lf 15504007331) (lf 3342703)) (node (node (lf 10478164998020239958028) (lf 918844280247222312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 129206509478091) (lf 972852292208590856) (lf 129206509478091) (lf 129206509478091)) (lf 1941709) (lf 819740897712504843)) (node (node (lf 1035923583015338118) (lf 8412679162496524402732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308438262711230546) (lf 7969786155846221561878) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 893021) (lf 1053967664244621323))) (node (node (node (lf 1105927) (lf 14362034262) (lf 1105927) (lf 1105927)) (node (lf 12819194011) (lf 9150539933640156676168) (lf 12819194011) (lf 12819194011)) (node (lf 15101304989) (lf 7969885260326791331908) (lf 15101304989) (lf 15101304989)) (lf 3547567)) (node (node (lf 2214731785) (lf 9150503880653881835548) (lf 2214731785) (lf 2214731785)) (node (lf 112713432342661) (lf 1035951066443415642) (lf 112713432342661) (lf 112713432342661)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 4228112411) (lf 1117010363385823272) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939107644646129676) (lf 7969849198544423469064) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958125) (lf 94567060422700)) (node (node (lf 15772000427) (lf 864791190053584950) (lf 15772000427) (lf 15772000427)) (node (lf 48934106488855) (lf 6494001599448057430048) (lf 48934106488855) (lf 48934106488855)) (lf 2105569) (lf 11543085096))) (node (node (node (lf 109960827576452) (lf 128658162139236) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819292319) (lf 8634031101774372962380) (lf 12819292319) (lf 12819292319)) (lf 123160269275294) (lf 3473749)) (node (node (lf 10403111059) (lf 1053928081825939484) (lf 10403111059) (lf 10403111059)) (node (lf 98531217785703672605851654) (lf 1071953476190060592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2040039) (lf 10469212167)) (node (node (lf 10625612834976808796176) (lf 7527136367765052981292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7449731147) (lf 1071931485487497224) (lf 7449731147) (lf 7449731147)) (lf 2023651) (lf 918844280247222283)) (node (node (lf 96768634470540) (lf 8412616123096857378880) (lf 96768634470540) (lf 96768634470540)) (node (lf 9076798002144061571222) (lf 972868784883023908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244301) (lf 112161729380396)))) (node (node (node (node (lf 548899) (lf 125357211287616) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 8412679173491640680512) (lf 16040583343) (lf 16040583343)) (node (lf 123709622493385) (lf 891803991053746214) (lf 123709622493385) (lf 123709622493385)) (lf 3244321)) (node (node (lf 112711552835717) (lf 8412490002516081475612) (lf 112711552835717) (lf 112711552835717)) (node (lf 6644359235) (lf 8412679184486756958292) (lf 6644359235) (lf 6644359235)) (lf 1153045214564909216) (lf 3506533)) (node (node (lf 10404098780955983101962) (lf 918834384642424872) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 44535120437257) (lf 720650709586149384) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 15033524320)) (node (node (lf 124256223805603) (lf 8486421102795223040044) (lf 124256223805603) (lf 124256223805603)) (node (lf 5704933395) (lf 7453277316283856453644) (lf 5704933395) (lf 5704933395)) (lf 16577781943) (lf 1026937269984591883))) (node (node (node (lf 872488965) (lf 123158993305676) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 7822338331533634011208) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 7969885249331675054128) (lf 6510321755) (lf 6510321755)) (lf 3211569)) (node (node (lf 1695883) (lf 900805693421453340) (lf 1695883) (lf 1695883)) (node (lf 55531042086981) (lf 1008923970718351446) (lf 55531042086981) (lf 55531042086981)) (lf 1876069) (lf 3252619)) (node (node (lf 14832345243) (lf 1117002666804314152) (lf 14832345243) (lf 14832345243)) (node (lf 8634004080183119200394) (lf 747672310303211528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301) (lf 85767946993675)) (node (node (lf 22542605918217) (lf 1026915279752085548) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564368595) (lf 891795194960723990) (lf 14564368595) (lf 14564368595)) (lf 2105581) (lf 100066027552796))) (node (node (node (lf 581639) (lf 128657222615126) (lf 581639) (lf 581639)) (node (lf 1392794) (lf 1008916274136957000) (lf 1392794) (lf 1392794)) (node (lf 1008927826794610844) (lf 999906875724660804) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227975)) (node (node (lf 5436219409) (lf 8412670146501176623132) (lf 5436219409) (lf 5436219409)) (node (lf 117111747289221) (lf 1053967664244621402) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527) (lf 3539325)) (node (node (lf 10805829783) (lf 128649974726696) (lf 10805829783) (lf 10805829783)) (node (lf 112713566560397) (lf 882780299124572168) (lf 112713566560397) (lf 112713566560397)) (lf 17248936113) (lf 100061598367755)) (node (node (lf 1417261) (lf 954863182601158710) (lf 1417261) (lf 1417261)) (node (lf 122610110882003) (lf 7305793446681575456800) (lf 122610110882003) (lf 122610110882003)) (lf 3195139) (lf 13690830888))) (node (node (node (lf 352267) (lf 136355146301546) (lf 352267) (lf 352267)) (node (lf 35738356162593) (lf 8486466156383682871372) (lf 35738356162593) (lf 35738356162593)) (lf 53332690018337) (lf 3359067)) (node (node (lf 1745043) (lf 8634085118581622439964) (lf 1745043) (lf 1745043)) (node (lf 127008023060679) (lf 6493884492663606050824) (lf 127008023060679) (lf 127008023060679)) (lf 1876169) (lf 1138728)) (node (node (lf 123708011454623) (lf 8265006130714777223212) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966972619) (lf 5682272791614206427148) (lf 14966972619) (lf 14966972619)) (lf 991349) (lf 109960223211592)) (node (node (lf 129754184654988) (lf 7822338327135587500096) (lf 129754184654988) (lf 129754184654988)) (node (lf 1777753) (lf 909823886718533668) (lf 1777753) (lf 1777753)) (lf 3211535) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 112163608428616) (lf 1335429) (lf 1335429)) (node (lf 91880723694654925561987088) (lf 1026926274868363328) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008925627905638600) (lf 972868784883367974) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3211559)) (node (node (lf 7527046280383705464964) (lf 8412535038512355262492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15235326147) (lf 1035944469373599828) (lf 15235326147) (lf 15235326147)) (lf 7181475939) (lf 3359083)) (node (node (lf 10671579283) (lf 1026920777309929512) (lf 10671579283) (lf 10671579283)) (node (lf 13490512009) (lf 7305631303900850290696) (lf 13490512009) (lf 13490512009)) (lf 7315693645) (lf 15435874315)) (node (node (lf 56628003282983) (lf 954857685043019820) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295916739) (lf 882782498147827724) (lf 14295916739) (lf 14295916739)) (lf 1693419988264583256) (lf 125351037190155))) (node (node (node (lf 4630618117) (lf 136353133035596) (lf 4630618117) (lf 4630618117)) (node (lf 16577454263) (lf 8412634141893413404744) (lf 16577454263) (lf 16577454263)) (node (lf 6510321749) (lf 7305793463174249873470) (lf 6510321749) (lf 6510321749)) (lf 3244351)) (node (node (lf 1433759) (lf 9150485866255372320796) (lf 1433759) (lf 1433759)) (node (lf 97926681079912863791333380) (lf 1117010363385856086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 107598678076771388835266596) (lf 3449251)) (node (node (lf 14832345229) (lf 1026932871938015272) (lf 14832345229) (lf 14832345229)) (node (lf 1679437) (lf 8191120055436793167880) (lf 1679437) (lf 1679437)) (lf 7449927727) (lf 1053928081825431563)) (node (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 121510599237829) (lf 972859988790345750) (lf 121510599237829) (lf 121510599237829)) (lf 7449862207) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 15435874394) (lf 1630343) (lf 1630343)) (node (lf 1423172670715166748) (lf 8634103157169387765832) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 6510338135) (lf 972886377069412422) (lf 6510338135) (lf 6510338135)) (lf 3391821)) (node (node (lf 10805715081) (lf 963856088204754972) (lf 10805715081) (lf 10805715081)) (node (lf 7822338331541218279556) (lf 1117021358502264922) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15503777959) (lf 3441023)) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 1062962225558880396) (lf 891787498379329544) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 958563) (lf 954868679756480523)) (node (node (lf 24741897609229) (lf 1026920777310224438) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 7969885240535582031904) (lf 135804250415303) (lf 135804250415303)) (lf 3449251) (lf 15033172008))) (node (node (node (lf 1400971) (lf 900805692213231644) (lf 1400971) (lf 1400971)) (node (lf 1441187619047604256) (lf 1035940071327088716) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 12986944728738600517712) (lf 3490139)) (node (node (lf 1745029) (lf 8634112140179386712092) (lf 1745029) (lf 1745029)) (node (lf 8486430125394151096454) (lf 7969624018563054534664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61030211084363) (lf 12214255627)) (node (node (lf 1008894837821505680) (lf 7527172396562072010796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040845519) (lf 7231817308207136849932) (lf 16040845519) (lf 16040845519)) (lf 991351) (lf 1053952273028038728)) (node (node (lf 7449485359) (lf 8412634137495366893632) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 972885277557686308) (lf 53332287348809) (lf 53332287348809)) (lf 3326223) (lf 136350985551916)))) (node (node (node (node (lf 1597575) (lf 123158724870216) (lf 1597575) (lf 1597575)) (node (lf 12953460911) (lf 8412724209487914467392) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189259) (lf 7969786166841337839658) (lf 52233044189259) (lf 52233044189259)) (lf 3457321)) (node (node (lf 647179) (lf 7896071240443822080028) (lf 647179) (lf 647179)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3506539)) (node (node (lf 33537319477275) (lf 918839882200645672) (lf 33537319477275) (lf 33537319477275)) (node (lf 1663051) (lf 747672307484622856) (lf 1663051) (lf 1663051)) (lf 15906726117) (lf 16643981323)) (node (node (lf 88859811120685952419553286) (lf 8634031084182186917932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 963886882651390098) (lf 8191327223218675843084) (lf 963886882651390098) (lf 963886882651390098)) (lf 2040055) (lf 136348502523994))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (node (lf 1581239) (lf 954873078205808712) (lf 1581239) (lf 1581239)) (node (lf 6241820701) (lf 972881979022901310) (lf 6241820701) (lf 6241820701)) (lf 3440961)) (node (node (lf 1140957193) (lf 8265060165114212745244) (lf 1140957193) (lf 1140957193)) (node (lf 125907840311491) (lf 8486529212276024311894) (lf 125907840311491) (lf 125907840311491)) (lf 15906676933) (lf 3187075)) (node (node (lf 2214846487) (lf 1008922871206674472) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 7969786148149640167432) (lf 44535388872717) (lf 44535388872717)) (lf 16040943791) (lf 136348502523944)) (node (node (lf 10994736874783047434250) (lf 8486529189186280128556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990910679573217476) (lf 882790194729222170) (lf 990910679573217476) (lf 990910679573217476)) (lf 210014103650366) (lf 125354795368476))) (node (node (node (lf 110510650499205) (lf 126458870415456) (lf 110510650499205) (lf 110510650499205)) (node (lf 11732417495893667069982) (lf 954875277229064268) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025162959) (lf 8781623065464292442182) (lf 123710025162959) (lf 123710025162959)) (lf 3342673)) (node (node (lf 1812127763) (lf 8634040082585348653084) (lf 1812127763) (lf 1812127763)) (node (lf 8412670172896167501956) (lf 9150639026026098540640) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9076870067985174806694) (lf 1105931)) (node (node (lf 14966841503) (lf 7822239236948668891180) (lf 14966841503) (lf 14966841503)) (node (lf 5436465227) (lf 7969903241739952013320) (lf 5436465227) (lf 5436465227)) (lf 974899) (lf 1026926274868150283)) (node (node (lf 90673421238059478307651596) (lf 7527172407557188288576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122609976631447) (lf 999887084515360800) (lf 122609976631447) (lf 122609976631447)) (lf 3227913) (lf 16643981352))) (node (node (node (lf 80999653353768227677749252) (lf 1008892084880736284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106115691323553) (lf 8486511192379956658252) (lf 106115691323553) (lf 106115691323553)) (lf 123710025212121) (lf 3408225)) (node (node (lf 10256777044239291965446) (lf 918828887084204072) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1646665) (lf 7231799291609604079624) (lf 1646665) (lf 1646665)) (lf 13355929156955920744490) (lf 13690830859)) (node (node (lf 1335331) (lf 8412616112101741101100) (lf 1335331) (lf 1335331)) (node (lf 53331750395921) (lf 792710503452672012) (lf 53331750395921) (lf 53331750395921)) (lf 974951) (lf 954875276826345483)) (node (node (lf 7449600047) (lf 7896161332227578953792) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 118753162035236) (lf 66526963769429) (lf 66526963769429)) (lf 3293463) (lf 125356540198966))))) (node (node (node (node (node (lf 548869) (lf 117660629778496) (lf 548869) (lf 548869)) (node (lf 12819226795) (lf 8634031095177303195712) (lf 12819226795) (lf 12819226795)) (node (lf 136903762043093) (lf 7305793449980110340134) (lf 136903762043093) (lf 136903762043093)) (lf 3391773)) (node (node (lf 112711552868493) (lf 7822194192156302082076) (lf 112711552868493) (lf 112711552868493)) (node (lf 5033730115) (lf 9150639015030982262860) (lf 5033730115) (lf 5033730115)) (lf 1153045214564942040) (lf 3391845)) (node (node (lf 963870385950048390) (lf 1026915279751708712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453641) (lf 5903651732698609958920) (lf 44535120453641) (lf 44535120453641)) (lf 1071986469458493610) (lf 737291)) (node (node (lf 11476983971) (lf 918828888023990316) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 7969759128750899150860) (lf 5839167571) (lf 5839167571)) (lf 16712130775) (lf 963886877550231636))) (node (node (node (lf 1597587) (lf 116561923440716) (lf 1597587) (lf 1597587)) (node (lf 864788446912544912) (lf 8634112159970596012096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765561280206010400794) (lf 882802289357127728) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3457325)) (node (node (lf 1433745) (lf 8633941003393546321948) (lf 1433745) (lf 1433745)) (node (lf 46734412161093) (lf 8634112170965712289876) (lf 46734412161093) (lf 46734412161093)) (lf 15772442819) (lf 3482023)) (node (node (lf 10805813403) (lf 954873077803057192) (lf 10805813403) (lf 10805813403)) (node (lf 129206375243971) (lf 1071931485487136776) (lf 129206375243971) (lf 129206375243971)) (lf 1941677) (lf 864776894657298443)) (node (node (lf 1035927981061849222) (lf 8486466138791496826924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308436063486623812) (lf 7305793441184017317910) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 892989) (lf 1117021359509012586))) (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (node (lf 1556650) (lf 963880277460566088) (lf 1556650) (lf 1556650)) (node (lf 14832804045) (lf 8191246189211708604484) (lf 14832804045) (lf 14832804045)) (lf 3178821)) (node (node (lf 3288473609) (lf 7896161312436369653788) (lf 3288473609) (lf 3288473609)) (node (lf 125908377215173) (lf 1053965465221333082) (lf 125908377215173) (lf 125908377215173)) (lf 16040911075) (lf 3441021)) (node (node (lf 4228112407) (lf 123151745499176) (lf 4228112407) (lf 4228112407)) (node (lf 100344827939109294114897932) (lf 8191210127429340741640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040960177) (lf 1053936877918584843)) (node (node (lf 11745452195) (lf 918834385582129206) (lf 11745452195) (lf 11745452195)) (node (lf 47834326425623) (lf 7969741125347505913888) (lf 47834326425623) (lf 47834326425623)) (lf 2105537) (lf 12214255656))) (node (node (node (lf 1138699) (lf 136354743648356) (lf 1138699) (lf 1138699)) (node (lf 864796144030826654) (lf 9150539935839179931724) (lf 864796144030826654) (lf 864796144030826654)) (lf 1008928926440472734) (lf 3490133)) (node (node (lf 14161207443) (lf 1116978477548650524) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821735768159698950) (lf 107759991914564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1892553) (lf 10470088732)) (node (node (lf 10625756950164884652048) (lf 7822284272944942678060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6375989319) (lf 8191327221019652587528) (lf 6375989319) (lf 6375989319)) (lf 2023635) (lf 954873081225707592)) (node (node (lf 129754184655018) (lf 8486403099391829803072) (lf 129754184655018) (lf 129754184655018)) (node (lf 9076770979996205891734) (lf 909820588183601188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260685) (lf 116559775957036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126456722931776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 8486466149786613104704) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 7969885243834116915238) (lf 136904298930389) (lf 136904298930389)) (lf 3277089)) (node (node (lf 112711552966797) (lf 8486276978811053899804) (lf 112711552966797) (lf 112711552966797)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (lf 1153045214430691488) (lf 3539301)) (node (node (lf 85232590831888008332066826) (lf 954863182198259752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 48933166948361) (lf 6125039683181291503624) (lf 48933166948361) (lf 48933166948361)) (lf 7315742821) (lf 15301927012)) (node (node (lf 55528088969251) (lf 8633995055385167888428) (lf 55528088969251) (lf 55528088969251)) (node (lf 6107619411) (lf 792710505600253964) (lf 6107619411) (lf 6107619411)) (lf 16577650871) (lf 1053958868151468043))) (node (node (node (lf 2483101701) (lf 125358016593996) (lf 2483101701) (lf 2483101701)) (node (lf 65424633159703) (lf 7896125307828606435400) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 972874282441506864) (lf 6241869909) (lf 6241869909)) (lf 3244337)) (node (node (lf 1302663) (lf 8265042150715703230492) (lf 1302663) (lf 1302663)) (node (lf 55530505150469) (lf 1026938369496268886) (lf 55530505150469) (lf 55530505150469)) (lf 59930162274341) (lf 3375481)) (node (node (lf 121506572230797) (lf 954875276826345512) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053955576194228362) (lf 7969741112153366380552) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1957999) (lf 1008892084880637963)) (node (node (lf 26940786663433) (lf 1035922479141044268) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785989) (lf 7969885235038023893014) (lf 121510330785989) (lf 121510330785989)) (lf 2105565) (lf 105563585773596))) (node (node (node (lf 1122439) (lf 136353804124246) (lf 1122439) (lf 1122439)) (node (lf 4362575917) (lf 1117002666804461640) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1071964470836330564) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 9731940489) (lf 8486457122796149047324) (lf 9731940489) (lf 9731940489)) (node (lf 125907840311429) (lf 1117018059967332442) (lf 125907840311429) (lf 125907840311429)) (lf 16040911047) (lf 3359103)) (node (node (lf 12819112095) (lf 136347495645224) (lf 12819112095) (lf 12819112095)) (node (lf 121509793800333) (lf 7969876220142187741192) (lf 121509793800333) (lf 121509793800333)) (lf 1941681) (lf 1035927978913873974)) (node (node (lf 26941055131685) (lf 8265096208204882935862) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748167) (lf 882793493264105504) (lf 119311441748167) (lf 119311441748167)) (lf 3227907) (lf 14227767336))) (node (node (node (lf 614411) (lf 774704900767809564) (lf 614411) (lf 614411)) (node (lf 1441187619047702576) (lf 9150548943038434689100) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 53332689952801) (lf 3391835)) (node (node (lf 1286277) (lf 9150593952646429409308) (lf 1286277) (lf 1286277)) (node (lf 127008023044291) (lf 7231754255613330292744) (lf 127008023044291) (lf 127008023044291)) (lf 2040009) (lf 11543830572)) (node (node (lf 123705863938193) (lf 8412580083304722071596) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714443) (lf 6125012663782550487052) (lf 16040714443) (lf 16040714443)) (lf 958565) (lf 1008916276754251848)) (node (node (lf 1433647) (lf 7896125303430559924288) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 972874282441244708) (lf 53332287348821) (lf 53332287348821)) (lf 3244303) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (node (lf 11215841098488869093392) (lf 1035933474257322048) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117012018962530504) (lf 999890383050244134) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227943)) (node (node (lf 7527046286980775231620) (lf 7379562406379015110684) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 13624729795) (lf 1053958868151517268) (lf 13624729795) (lf 13624729795)) (lf 7181492323) (lf 3391851)) (node (node (lf 711654513434574986) (lf 1053942375476805672) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14564270277) (lf 720650712538939400) (lf 14564270277) (lf 14564270277)) (lf 7315693613) (lf 15704580202)) (node (node (lf 56628540153895) (lf 8265096202707324796972) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295916691) (lf 7969876222341210996748) (lf 14295916691) (lf 14295916691)) (lf 206716307161204) (lf 125353654517850))) (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (node (lf 16577388711) (lf 8633995070778330677320) (lf 16577388711) (lf 16577388711)) (node (lf 6510321741) (lf 882809985938522174) (lf 6510321741) (lf 6510321741)) (lf 3350935)) (node (node (lf 1695903) (lf 7822338307344378200092) (lf 1695903) (lf 1695903)) (node (lf 112713432342723) (lf 8412724221582542372950) (lf 112713432342723) (lf 112713432342723)) (lf 13134604257418382180388) (lf 3473785)) (node (node (lf 990879889489084556) (lf 1117004865827602472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535388921925) (lf 7231916385199915925512) (lf 44535388921925) (lf 44535388921925)) (lf 13503516619794991923246) (lf 116553870016523)) (node (node (lf 58827026571307) (lf 8486511174787770613804) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832836821) (lf 999881586957221910) (lf 14832836821) (lf 14832836821)) (lf 210014640652382) (lf 117658213859356))) (node (node (node (lf 9740061023700435124228) (lf 15704342618) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1564735) (lf 9150620998433449492552) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 999907975236288582) (lf 6510338127) (lf 6510338127)) (lf 3457357)) (node (node (lf 11879456905) (lf 8265105201110486532124) (lf 11879456905) (lf 11879456905)) (node (lf 8412634141899923931268) (lf 8486529217773582450784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 131407143526599) (lf 3473791)) (node (node (lf 14966579355) (lf 1117019159478976552) (lf 14966579355) (lf 14966579355)) (node (lf 1062970472097464460) (lf 7969885227341442498568) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 958547) (lf 963875879145439243)) (node (node (lf 26941055082509) (lf 1053942375477100598) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 8191246169420499304480) (lf 119311441649815) (lf 119311441649815)) (lf 3514795) (lf 15301640232))) (node (node (node (lf 1663115) (lf 918820090991149084) (lf 1663115) (lf 1663115)) (node (lf 1441187618913386528) (lf 1053954470105006156) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 12986944728738600517664) (lf 3318163)) (node (node (lf 116558702723204) (lf 9150638988642703196188) (lf 116558702723204) (lf 116558702723204)) (node (lf 8486466154191170060422) (lf 5682272789415183171592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61030076604459) (lf 12885426187)) (node (node (lf 1008911880453079196) (lf 7822320301741961707564) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 53331750412365) (lf 7305604284502109274124) (lf 53331750412365) (lf 53331750412365)) (lf 8121147495) (lf 1053952271081603083)) (node (node (lf 3154468903) (lf 8486421113790339317824) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 108857020432420) (lf 66526963769431) (lf 66526963769431)) (lf 3162391) (lf 109963377180726)))) (node (node (node (node (lf 1204363) (lf 125357748158536) (lf 1204363) (lf 1204363)) (node (lf 106114751766673) (lf 8486511185782886891584) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7305793452179133595690) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 81605370723245044590002182) (lf 864776896402423836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235375299) (lf 8634085149367948017748) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3539307)) (node (node (lf 51129505521677) (lf 954868679756480552) (lf 51129505521677) (lf 51129505521677)) (node (lf 58829979623499) (lf 882780298319003656) (lf 58829979623499) (lf 58829979623499)) (lf 15906726093) (lf 16644137080)) (node (node (lf 88859811120685952352403462) (lf 9150539918246993887276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 8191075027137100775446) (lf 1744981) (lf 1744981)) (lf 2105593) (lf 1026943867054456843))) (node (node (node (lf 1155205) (lf 126458065109076) (lf 1155205) (lf 1155205)) (node (lf 2039991) (lf 8265096218100487585864) (lf 2039991) (lf 2039991)) (node (lf 6241755165) (lf 8781623061066245931070) (lf 6241755165) (lf 6241755165)) (lf 3473729)) (node (node (lf 2214731789) (lf 8412634117704157593628) (lf 2214731789) (lf 2214731789)) (node (lf 125908377182403) (lf 9150621006130030886998) (lf 125908377182403) (lf 125908377182403)) (lf 129757741859012) (lf 3219847)) (node (node (lf 4228128799) (lf 1026937269984591912) (lf 4228128799) (lf 4228128799)) (node (lf 51132458639373) (lf 7231979435594699227144) (lf 51132458639373) (lf 51132458639373)) (lf 16040911055) (lf 900814488306286603)) (node (node (lf 11745468587) (lf 8634103141776224976940) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 8781541976481743814682) (lf 1761367) (lf 1761367)) (lf 2105593) (lf 126454307012636))) (node (node (node (lf 79174032212100) (lf 128657893703776) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 123710025162911) (lf 999917870841004112) (lf 123710025162911) (lf 123710025162911)) (lf 3375445)) (node (node (lf 1237139) (lf 1008892084881145884) (lf 1237139) (lf 1237139)) (node (lf 47834058006599) (lf 9150639029324633423974) (lf 47834058006599) (lf 47834058006599)) (lf 1892581) (lf 100064618266635)) (node (node (lf 1318945) (lf 8412535047308448284716) (lf 1318945) (lf 1318945)) (node (lf 5436465223) (lf 8191264170624869285896) (lf 5436465223) (lf 5436465223)) (lf 811091) (lf 1035933476740448320)) (node (node (lf 90673421238057828838834188) (lf 7822320312737077985344) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118211661586583) (lf 8191327234213792120864) (lf 118211661586583) (lf 118211661586583)) (lf 3293449) (lf 100067101294636))) (node (node (node (lf 81000833945388945089052676) (lf 1026906483658653724) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460897) (lf 8634085144969901506636) (lf 12953460897) (lf 12953460897)) (lf 141302345490649) (lf 3440993)) (node (node (lf 84023517546408279781031942) (lf 954857684640038952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120453701) (lf 7305586267904576503816) (lf 44535120453701) (lf 44535120453701)) (lf 13355938164155175485482) (lf 14228185172)) (node (node (lf 2617548835) (lf 8633977040986658373676) (lf 2617548835) (lf 2617548835)) (node (lf 53331750363153) (lf 909804095509135372) (lf 53331750363153) (lf 53331750363153)) (lf 974935) (lf 112156226453515)) (node (node (lf 11879702699) (lf 954868680159297600) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 122052099571748) (lf 66526426865737) (lf 66526426865737)) (lf 3326231) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p21220 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x178e03485e28d13015464f4007809a001a25ac13d19b505160fc814481f304f407c405b808e016a02bc04700ad01660238058833315bc25a410d80d60432025c04b033106ee03681ba821f01ac08742e5809a0b92171c04d05c50b9e02682e6833f012c0cf419b8096066a0cec04b033903ee02480fa81fb012407e432180de0c8203fc06900fd0e9e2b883a6875715c41d543a98ae20ea21d2c571074906f603681bc8b2f15b42cb459b8ada166a1d1c571074512de2b784b6896315bc25844b38ade12ca341c6b50d11195636286c08c8b1b1432a46258d8a1892303c6c50c0d173e35685ce8c331af430c46438c8a190a314c6450c51182e322860a8d031a0c34046758d0619d2333c6830ccd196634186588c131a0c304469b8d4e1a6a349c6a70d25195e35386568d171a9c34545638da2158a34ac6d10d2918de31b86a48cf318dc33c465d8c6e197233bc6770d45183e350860e8c231afc30845ab8d9a16aa361c6cb0b551b0636185aa8d531b042d546338d9216aa2e8c6c70b55158e354856284ab18cc12a400f8ba2003a2e7c5cf001d0596062804702c934160298d04996f01d465b432b80ee0caa04bc071012d025603880948347014c0d1432d80ee0cb2198c0770661069e02981a6834b014c0d241a980a606a20e5c07503950bd602a82f4820701440814063809e018a049c071012502460388090820f0144083410580a20412074c07301d1045e039811685ef015417b42f980aa0be2179c05505e5325e14b8c9682cb059402b414d829a33a60288ce88c5b129c01546278d4e189a310c5490b65187e0688071012602440ba8d1d02e517a62e48c7880fb06ec30f86210d7e19dc31685e9042a01f41348d1480bf00e4028805e9a3b172463d465b8a5a0d421c1c65b0705346e24285b285f7015417d46358a4207a230bc6170d5a18d268cc455134117c61048542813f17c404f4d178072013c02f4065807a0192652c64b0bb517ae04f8ca50bd5345608c81729a272b1c22a8ab298e315b46384cf180ea07fc05d432f80ee0cba111c2230175339e04f8cf101f50cce03b8332828b05140358ce68d2f1a5c3628d118da616da004c22d0011339e06e822d01fd329635e865b0701172e2e5807c8beb17d404f46ab8772106a30cc5eb013d180665282188bfb1b1435585628bf3011c0d6802f00ad177e2ee862e81f303140d781f30013011c07c86770c320664004800519cd03e602385df0bfa03e22f6c5f90c011736007809f0bda1732324c6ad0c91343e06f86ce8ca318dc32845cb8b96027a686cd0704ed059630681648bcb17742f24d0b885a0e3c228842299fb15b467e4d09849e084413b4cd7809e00ec66b4cf5809e33d2683c6b30c79341610081a29a07165c680c5ab0d621b14361461d8d4e18722ebc5d70ccd33fe658847699fb15d42cb4cfb8da619be362866e8d671ad435945f38be6027a2ccc56d0aea16641c4842f0d620e94330c6c50cc133d606b8cf499f305c41414cdf8afe11542dd4cd981a23362641c37508c91b3e028815919bd193e35686168c1b18342eec6ad0bb9017e067805e81ff012404f8cf101fd18ae31582168c2716ec2f0c5ab19061b3a2e9c6bf0c3d172e2f586bd0bc1001e30986190b96174c2ed864f000d17be2f7809e800f001c02d464d8d5a193267bc36d08d133be06e8cee81f3015c00180f88bc701f410a85e30d7e18b267ac03b00bd33ce678809e99df33bc04f45f98d5a17e2678c5f90d5a17ba677c5f10bf603e2003c00705c93366038813119b117de35e85f699b7012401780c500ae027c66d85da8c071a843014ced8d7a184a325c6bd0c9517b635f85ec99d702941134ce981be040a673c0f900ae17dc35e85da992b01dc64a4ce58ba61862671c6d319c31b1434b4cdf8466040a66ec2150c57027c3158cdb8d7a17aa66cc03f01210186027806098df15d42dc8c6f0b29335e06a805e99ab0dc42344c718aea31c2669c2c119a3111c1de4ccf831215aa2ebc5d70d7133362bb85948bb31abc2ec86cf199715d42dd45d58d66175431e826e8b07160c17083ca8c7318e42ec86cf199316042dd4cc788ea331633086c50cf9330e29285b28cc71ad4331466d8cda1b443024cc18cbe32fe368866c997b19b436886ae99770f2c32f86698da219a2112c225043a02ea65cc5450b6532de10281ca996b1654659c47519631acc35a867e995f15c41f88387074532b6009802705a932ae5cb81d7185132a603b836b052e0cca653c4c90ad5329630986bd0c55328e05280a908c9328605480b702e917ee35085fa993f0bd464ec4c909a215aa64dc0ad016600aa64cc5ab0d121ad43634c9780aa0dac1794c9586da0cca649c5a3083532461ba80ba991f038c1ce4c8d88860d5a645c5650ad20f92231c04f00bd05ee221835a82ef05ec052817687d314b42d943e387d2159c1f1446188c602dc2304c898b5609bc36186c50c75321e22585b2990b10c418f8511084216ac3368c838da21b02640c56d0b2e12cc63fc6b10d0f1b143434c7d8b56189c35386c898f714b463cc4430b6531de218831f084d31d6216842298e715b42ba84dd0a5e31c62cb85b918df1abc636c6d10d9d03a6074811698d715b4200859a98d315b42bd8598872f0e541cb802a98cf10b42288c65871e10822cac56d0b29) (ReplayFast.packedGroup 6 0x8a42c7818103760fac30a8569037a14141998b5e876b0bfc18380b3015e013c1da846516a1300e059801d1c250ed617e83b5180611cc20d4c03860a300a1dac305076a300a36fc045045a07e436f80fc876b0bf41da84bd803a004429284bd05ad384e292851b065911ce2d18472876b0ed42d9405b998a0eaa006c00d000a016a6efc5171bbd160e1c385829c1f007400884bd05b1174e29585b288e7383411f8e0f08e6014c2e98c189c1f11cc7078c039c1a2f2602a804f16ce0c1c62d4b1b870e0e8a239c241179211cc7078311047e174e2e986f888e7383c05780a3009e05e438484731c1a2c6a5e4ce0f015e028c0bc8bc91c2613bc70b4bc980a62f24239870897c72f8c0d88c029c370154029804f060a0c44595476b9c360fbc1fd876a9c371dbc1f887909c3306ac0d68b3c98c302bc02a8051176a315411684c3187a1a946304e0f9c1a383a70bc7091c2e1be470a83fb0dfd385e38486f907ea1c0a70ac05500a20e4c1f34e13816602bc2c384669c1f168c62f80511c1e2eda2e9c4e90dd2174c3794e0f80aa383c1e28c569c1f01442d18e0e9c230144707c05507c61c0a706c0b3015e11925a3c051009e2c141168b469c170964664826f0ca7190c36d45d3832e1c4a0dec5d309ee06f2003c007033519262b4818c866f05fc0fd819a86430d7419b82b386420acc32486529c130dcc17a4e078152029c2a14677809205242f9462384f6091a30dc39904270a7c2b541bb83ee067a026c04d098601bc27b81810376186c0cd41bb842606ec31186370a6d084e10986770a6d38166a3859a9c0718cc34d84f89c031a6c3394dff8fbe01ec3d64dfd8d621a1c258466d884619b40914dfb872637e62c7856a9be714546f9403b807601826fbc495096137d6222848a9be70aa425846978d2e13e26f8c2ab1ae9363e21a8d8e9bdf16c409b803f012937b632c868c9bd710b422984209bd314b404781e89bcf145c1278191042207826f2c041012d378e29884c49bc3110c2e486bc9bbf064425b4da39b4611da6e9c5791ba5377635885969bb7199c1d14dd988960d5a6ebc07100ea14ac0f54dd5881a0ef26e1c07100ea08846e14dd387e6340233bc6770be5374603b807106ad373e24a84b29aa310d46a84dcd8ba2372e359859a9aa315b41fe86c30ba2199c6a84dc9863e10826e3c3890749371618f84fc898f131c2b54dc38a4e07a26e0c6330d1612c26dfc69b09f5352e6a584fa8bc317842dc4dbd88a6108a2ebc5d7074935fe6bf83a29b7715b46804db9840a061c0d2493f927e24bc1548926879715642af83ca9b6f0dc43444db58a2614c432a86d31b5536ce0c5856a9b6315ac0c5824c9b5f19bc33e847685130d9414484c305cd11b6236847316c536b60d6817f032536ae2be85b89b5307fc0e5851b0a05369e0138d9f072e03da6d0cc7f0b2d180e02886028f0312540cc47719b4202ec039824c8ec71dc43b182ab0f011dc615682a70ee1369667d84228c0701541f145e786220c345d5407f8c06179c03f4da38d021b0a6d0c075040e02ea673c20b034517b60248ce6821b050c08685ed01f5367e251821f8b1a15aa043c21f0a5a021c0f44d8386e20be2679c36b1b0503f609e8cf301f9367627d8d9b84ae36660da82469b2f31b42db4d95892612ca6c9c38707de0e926c7c3871b1d364623b86810db1363e1f78cdf074a198c36a45c38b8616ca6c6c4410b65362e22083bc9b13038408b4d87840e099a6c2c51b0b65360e14b82f485bb149c2d942d385a6005c16e4d818b7e16ca1a6c041069a0a4416a4d7f8cce1b0a6bec5c10b6535ee2298d79885a11da6bbc6b119f935062878d409aeb198434384b10abe0e8a6b9c43b055a0d12214c459085135c629185b29adf17242434d6d8b8a123a6b5c6330d3613f26b4c6b10b35359e16584be9acb07141264d638936140a6b0c2570491357e30486c29abb198422a867d08e9356e22984249ab334dc33f4d578cce1ae42ca4d558d6216526a9c5c70b65354635983a50ab616526a7c2a30961353624f849d005534f621c8d3c9a971a543544d4987fa0e8c151835a8447086c1114d31885e34c26a3cd0704e105ae0b7816b017535160e285049a0334042ca4d43838a091a6a0c06f00da34d269fc6b30d3134f6035806904a234ee0b181229a73342c3388d378d66165269ac49509f934ce2e485b29a630e242134ca58082024a5c7c32f06660a440bd42e5819202f40638b8e80b70b94652805a9a5f128428140398072024a696c52d06b1123624685af091118b60a981028a8f151c2d944db895218b226bc02701c60bec26b84db0ad534ae22485b29a530a6c14c856a9a4f110c1a84d25850216ca2f2c5e500fd348e0ad81029a4315442d94d1f885a174268ac4470b65336e29381ea99a7098405d46cd82ba1b3264fc4050726334a648c53b0175186e29b86370c351b4635382d88d9b0834648460d8a3614220b3c60d02cd1b2e1b882f28bf70c64030400f81f617ec00746c9851e0b520f8c02905ad01f606381f100da0744016807c8d8f0dcc362c28f05e90e0e30c83828d830a1417246bf82b233a235ec51f0b651ad664c81988d5b16ac32182708d4f0a54149856a8d4b083413346a38076118a350c6c30d0211d22f1c1f30356030401981d70bc5187e01f81310c3d)) (q (ReplayFast.packedGroup 6 0xc2418283c106021e1c1dd8b4c82cf113c301805300a2059c1838c15176a0f245fe81ad0e7104ce05780a3026605d20b4c01900970044222844101ed000e004844f0c06014c028804f076a000c0b48367033e2cf45b08b03165e03340f983c90dc219dc5928ce502fe06ac0258229045a2d140de82df090d06f605780a3037a059a0cfc169089e0f04708416980aa013c227860300a22d5c0b48afe8007113c301805500a2000c117822b06222eb461583c3033d08ae02a822f089e014462a8c2d175e03241b081af03e60524115802f073a0a2c5ea846f0dc612d21cec0af014601540228487091217240b9811902622e6c03481d70b95000e227860300a601441848307182a2ed40018c2e85bf02c405785c904cd000e1b3804502920f2437080c7035e07cc30c85ed0bb6000c02b419f835e1ce207fc0ff18dd05a61e1870282cf113c3018051009e2c645b08b0308de0f243c8409f889e180c02a8051009e2c545ab846d15fe0f0c3c8400985fa067c00482df02d20c1c181830902ce027c625416785be05a40cf80090b8a0c24181830705fa059c6254169833e002416f85c500aa08bc0b48311037706ec5fb416980aa0bf462a830d02d2311216fc009033e0bf402a804f073a2d5c5aa830b05be2d221cec04f05fa0e745b082ff05be2d3a1cec04f05fa0c141808b4d05bf17140b441f78bb233f20b4c09f02cf12f42d9409f803a00441dd844305a901361dc81f6801300240cf82fd009e0074008809f009a2d8c17f8b5107720b540b485c508e501360cf8009013e0bf4240847d08fe059c17f804d00a6013c00e80110bde2ca20fbc16908e501362d9835f00a2013c0b48afd162604f4026418386be013c026c183166607dc2a28c030a9e2d4c5a5804d166d060e058801b0a4e146c0e541698772383a0b3c009033e059c201816882cf013c2d1847f08fa0bf420b85b307a60f34707856b169a12e429287630ef60aa43c5409f809e002402a8b59003a006404f83ad079a0e7204fc009009e01540cf8b5905fa027a07ec42f1b8d027e027805508fe11f405980af08d2100c1e985b3164215ac25c8055009e383c5a480531656153c59c852503561d8c49f400987da067c07e805500a6014404f830d0606059c201840f18ae30345d6848117a6031409e871b0e0615e42ca86af18da16ec0fc8009035a2fda0b3c303061a015402980510032004462b8c0d175a120407b8bd30232031409e816717ed027e0cf80fd0ac6120423f85f308fa0fb42fc8403081e0ee438185b30e3615b42bc86dd018a01540298051008a0f2c6218ba918120b8416f83c70b2a1abc0c1809f03f6151462743cb8a1a15e418385950d621abc3438669079612c4291870e8bf3031417e805500a6014400c801101ee04642d98e0f0c1e0c1c5d38c070bf22fc2307c0c500a601445d48c0917e617e609e81668be70bf402a801d002217bc2f1cbcd060e2f3a2b1c2fd00aa007400885e30be60c1c2b18c4d0bdf0ee416c85ef05a9158e24285628be7015400e8011188e2f5c1dc82d905aa12142f7c52908e5178e02a805300a2006400880c50bc6311c6088bb1077204f407b811902ce2fea2f1c307018a014c0288019002231345db8c17077204f407b8bff0232059e0b385f88ac72f741838bd6851b16546cb86ae851702bc051805502ea05e408c813104d2178c5cd4185830a08aa117c05500a6303c70d8c0c84572fe41888bf6833f03f43844185835a1cea0b4c0b3015e11a204fc13d013e17cc3078ce5027a067c114824304d205a20c1c1850306158a07fc4c303f617bc32682e700160a3414580ff045e08ac2ca85630d5d03f623580fc8a6f11941f14479892a143c25941658ad215941f340fd82ca03f2239c0190022321c07b40fd809e03f47068b62876b153c690416581fa0bf4239805302ca1aac1da8479060606ec604437f815e028c0298bcf18120dfc0ba827f026209a408c8c270bc62e5223cc0b3015e01542328c56876b03f41da830300aa2fda1dac16505fa11cc35580fd17e5059607e83b5061214dc2cd86b90d761a04321847908ea16a421c805308e2059231bc49309610596062805300a22ed460a8bfd027a00bc0bf805702ca176c1348ced0c6e09bc0fc80088c6f014c60a8051176a07cc07c819b0452318229bc3b5061203f423980530e7a11c65fe81ad18290ed6239853701fa015462a437f815e028c0bc40fd81fa0ed418882fd08e602cc057841908ce2f220a2cc35028a2eea1bcc5750b6d06ee0d686e881fb0ed4186831103760de41bf84730e36166c35886af0d721984636868101fa11dc21a84390dfe03cc37340fd8dba0efc02a805300a2011423883ab0dfe18dc1dc8ba7180e332c11681f901f918de1df805500a601445d78c0f1c2a15cc2c786df0b7514de200871a876b06ec02780551c1a2d62144c52d011e0d6a0dec27b02f106ee1bf8379060a0c1c1da85c70a920bf42d68473016602bc0298051009e011400e846516ce2cc45828b6b03f6130c0dd8b0b00d6050c2fa86510c6e14dc279833316be0a241df8418837702cc057846508e61064027805316622dac261805500a206ec5a381bd07d6163c2c5874e837b015402980510ace15a426e823b0e9d06ee057804f00a62cc45b584c303f602cc058805500a200741228267166a) (q (ReplayFast.packedGroup 6 0x19325eec4930aee32025ebc5711afd049603c8124979b095c1234199868a37b40cc4bbb8a222eea5e4c52f0aa52ef615685110ae21b0c2e885630cb21a0c1a281d50781084e14e8212977718cc34d8bb69763143c5d84bb7892e14c427c4a85950a145c28a898e950b26fc28c8a849763144c288898a975f0e141d24b9b897e13b416a48bd917a2e6c45b843711952e6e21c843f14bd22f621d8435087a22f25cac1630d5909ce12c827083d3182c321816304a20934123810904ae34ec1398079041e07a25c9c0ff16d731fc2cd4b639aea35a25afc07903d90cb614b836b06592d6608b824c9697143c32a4b478212109259ac265048d2cce126824702aa045a598cc9909652cb624a850f1c052cae0b1885a9653162c26e4b158afe11643094b0b816e099a55dc45915752c160b187c09603356423b4ae788aa2aba3bcc0030ef11d4600187508eeb000c3ba45378af214da55cc69b0f0d1e8616182888f230e64015478b9a1a16523c3c50f1a6916e60848d308b03160412c85b88f0315642ca477b88961ac43308d488bfb125c2bb85fd1bb91dae1d485558cce1a32236c46d0aaa155c27e8e01084d11b63548d6b197e11b2307c60f0da91d9e1fe83ff14a11d8e0a980e5022d0f2e2ba83cb0d31186e30d83328e9f0424124473d82c60492231c46306351cee2298455151119a61c48deb0aea19a239cc39b0ad51b8e1c48d310dc333041d146df88b22ae236ec53108020a3233dc531051919e66ba86b08cef114c0fb466d997e19ea334ccbd0b2d17662ec859489ff125c29884fe8ca3115423b464d8826121a316cd57074518ae162835a8c330b3c25f460f8d6633f22ffc22105cd17e6167835a8beb19546bb45f39a7e33322f7c3fb07fa29622f6c0030ecd17562b785628243058c09045cb87f60fbc40c45a187ee20da2b1c50f092a35aa29bc3f71a0113de219866c86430a1c19044d7819a0862265c37309ad0f0628783c0837b052c0de41838a42060a25ec3ed1c2d12e60178dac821b03740864429871e10a225ac42d1ab512262208dd4845f055c117428988960a22242c50f0f01120612c8cc888ff10d46c9447381ca18b2237c51d1ac505a62658168800f130c003446d8abe109a22dc2090175103e206848687971acc2cb43c982e237d21e3c405077908060c885171b29003610081a8800f003400343c386ea057423243b5885e0ed21e0c2ad0f010ed621e843b11750e9e41c84330f690e762c7858d05ed0e0e15682ab1249033e1ed8cd48073033c01c437f8ad61a9c1b3c4a500550a362ba828c85cf171c2a942df899e3822145c187196d00265f181af001108be1b684648457147c25383270a0506f60948116837703640b98179044e067e22281858b8a0b720c1c1c503cd05a62b28569199e08040d24149808202420a2c06300c202a400b82f281ff145425840c98aee124c6fe8596809b01342cd40c189be0b6203ec42f07120e8a026c6b1085e0e24026404f8baa166a026c6610745011605980af00aa014429b4009835a2faa001c04d00fa01140048055009e030407f8003028a2d52001c04d00fa000c2d182fd01920024227805500a2011420c841b075a0fac2c58149018203fc029804f02d20bfc2378b2916a6130c3d0416980a6013c5968b6509861c4a0a4c0b30162150c28d862081ff015402780c396262c5c17f8b148183000c0578045014605d417e80f31925011603e804d00060024057805500a2013c022846b01fe067c0b480c116922c5457f8d1b02922d5430f836115e201a4061833d0a9e2ce40f98382818305a4028804f01822bf458981491a36060c5a640c1850a0bfc1b38169015e013c0228185162e05241e48d1b0c3e2bcc2a78b3b0182194417384c30a8a2d92060c06903e603042fa419f801205a40af844f02650616028804f15fa060617f8b0081ff01f4026805500a6013c062cb2b16520bfc596407d80aa014c062807d061a303403e830d018a01540dd40f9845a03e2064c01900220edc07b8445083501f6062804d0006002417e8055019203fc5e68483090a16cc02a8053180e153c61281af00aa014c60380b1015e028c008801b0a9e146c29285270a8a300c61281cb012a31246208c1f1726060427b807c81ff01542d18c4306c201445d3844f02be03fc1df8417076e04ce2e2848a8193015462185a306c2032417e8419077e04cc2f1814588de1c22099c05500a6301c0288ba7015e028c0bc817504f6049c0a240ff8e0605241f6846b0816100c38d86ff0b361ac433083a7071a0e2407d845b0cf217fa062c307060601340048051018a1c0c1e48ba8818b002422783bf060e0c0c1b3804d00060fb417e805500a601445d48ae71812168c0a4813308360eb41f5858f018a0dfc5f940c5808a031436e871b0dbe03fa099c009060e0c0c0268051175205240298c0906ce000c22780450032004420180f717e606b422285c5091616cc09381310a9e2ef45ca82e5184e01ac0eb81f30c55013600182fd003a004402683b905a9013617e8003009a1714099416780aa01442b4856507d504ce35585a10099027e2bc85948007000c004844f0c0601540b4813302ce027c117819f18aa2f542378184833f0bf402a80510ed60c3c1888c43175a0eec1e1878682cf113c0b481330c060bf402781670ed6) (ReplayFast.packedGroup 6 0x399454a428d885a03cc22985ef09be1b74289828d1c8219ec50246dd92ee1b744cd428d8ada0a3420089770c5b093c2fa428d8ada0a346e68531049e266a2f7ce231412267c289824f0f3a15242a88531189a250c369821115ca19522b0c4eb009a15842f788568b7316e41a845ef8bde10d4077802108a619a43d3862d09be2b7c2be897900fa197c6368cbf0b7635846de49798a520a8c25f456189d601342b089790a261faa4bcc561086a15c44bc83fb1382137c2cd8dcd0d621abc6708c6d1b56285c12789ae938326cc50d824f0d52137c34a8d9d15a516e618e85b88ac314a422584530cd21584289898107f6137c4e08c4d0da619845f989f300f919a622984350aea0ff469b86710daa358c6de456188a614a4225856107f6137c33489c11466093c5144a33886a15c47108c4713e70c7415183508cd3313468d86d3063a198472883508ac3114c21a857113d6260412786a918da3134733404d89d603cc53886691c9a01345508997153e28042b6824f0d521a546ce84df153901363348e4d01e629c427589f3009a2b745108a7f14a226e43b382a70ac127ce2b88a4d1356284c5218ac8809b15c43348e4d01e629c42758a33009a2a044f98a43131101362b882a7148a0ffc0264a45863e26ec511824f09be2eea521c57507fe305a519c5711c9a278c519897b049e148c3548d3b197e042472a466981e629c427586691cb220e4522899d1486281c7168aaa948b2914657831f13da299c4c18e2d8ada100460f4caf88a6346c3ce84010b361acc6b4479d89be2aa2334c0f314e213ac2b886690bde1e7456a8e2d1432307c4d8479d8bde114c73486b10b3629646638a868cd303cc53884eb0cd238b42b880ef12f20fec3ce89f114f2307c4c3479d87f60a9c1bd8caf0f3a166c358866107551e762b8802113661e7450d8ab5049e18b43548bd70d2a0e146ce856b0b162b4a334c0f314e213ac229866907f6331c73486b10b3620d2734c3890cc20e92334c669147227744ba857507fa144c1278dba8cd3114c18f85110cd2346c733c4df14ad29164ef8a2d12ee291418f824f0ada3882732c6b10d5e30966708c6d1b5525e62b88a4f12f230944f04def847e37ba731c459197e108a730c3f1108d35761fa8836995f0fec6ae8cae9cbf282c12789a0998f0a9c1bd83fb198e01f2728c2a300f9382e11882469bdf361c052814f1bdd361e1268d87049136d61088e0a9a2319546884d3b849a09241038d3a9b3b36d429884971b3929c65388e509cbb14bc173434187120c7c1fd82a706f60e8c1a086570cc9396e1538c469aaf355c03e4e599cb21464288899c9cb3299428989829caf0e2463a4e55871231da69dcd3b0396005401482d49ca7278415389f09ca3394421b842d14b9394652f84311521393e24c821e9c5b38b42888513130d36f61c48dbc9c9b393428885131311393653f8519137118b624f849d1c65185e1fe83ff103915861278c468abb15842ae862c8bf3112c294808b0bf1097630b825c9c97162c23283db06ea1372724c435085e2b22720ce411401391e108826e9c8b2b241c48aa09c872b24550842f0751390620089de9c7f10d42178a129c7b218441283fb108538ee1c38bd68df3000c37c46e3885e1b8a71cc42d1531008603980211c1d38de18f8e209c6b0fdc20088189c6700ac718c1131c1d38be40e83f9108d07fe0ff81ca99df127c2b54049809233ba6d5c4970a6236746d54e2d9362146453b4e2b8a463602714c45906f1389e1c984070779389624b853119fa31c4358825719c2366427d441d99fa17d43578c6d083a3132711c529190d388621686a9197e18cc34d8453096a37ac084855f0ab613f4309824b836a092a70fc45507ee0a3270ec435085a2a5a048c03f0121386e21c842d11c9048621c81209c2f06d42ea4ae788a62b9a70ac437085a29ca708c58d094a15aa477ce11159210cc4774e11885a10e44734ddd8ad2159c6ee4c039806038412642cd888e022c166835a9c1f09341248207039538362928e09888e354a701c37b08e937f6216843713e129ee53d8431158537d6216887a9143227c21688a09bbb068426e424b84ae092a55bc459156d376e63f85949bab010c16b4dc787962eda5ddca8117762b6a6d6c56d1b99365e2c5856a92a308444a84d9384c6091a6bfcd7f118a10dc4774d7f887e10e454046398c7209c2474c8e9086e10e445f4d6b887e21f2474ca7b087e23a26b4c4530ce21b5425a8d63999635860848d609ab709646444d5984223222531ca950862298a6a4c5890ad534ee64981ca9a6b2654216899683a7143c0e98dcc8bff149c2ff48cb9a6a10b421988ca9a6b2a4421c88c8996732cc2cd4d218a1e36846fb45f38a1e17cc5db4d1b976e338c6264d0d8a2e1952676c2ab19cb37dc66acddb0d1933061c38ab4989f10f46274cbd885e10ec5394cb7855a0aac51b4c93893e12fa630c42f086a2b1a62bc2ad17ad313e217843511bd2fce3378ce11a622fcc27f4c4d8a6215f42db4c4787122f5a620c2ad1ae9074e24a859b0d621a1c67084b303a61e1a616c191190130961fe8c1f8aea305e1278d009823093c3614a71885e10ec21a8a7097e706d45f94c03849a2cd408b4bff8b0e15aa5fdc443090d2fce084824c97e306d43c34beb887618ca5f1c5b10b5a)))) (q (q (ReplayFast.packedGroup 6 0x13452546e185561b84211404d849e01324dcc24f13712a3e054846894cf2a3c217843114cd2a3e54c843b14f119c621186710cc601f41558814950f0ab45474a2b955628ac543824f18ad2dae21186750cf62012594c24f1c752a3e1558a30947f0e241c78a8e821b10bc561404d88b228fa010c04d0042216c079810c962b0fdc424410d809a00840868adf90a619a441e4add87fa20f229bc56d0a6d092e35886af19c231b43c3824b19952ae6339831f15712b4e2c5856b06cf128c1b34a518a4a0b041a84a3f871e1b0c58a867504ae1d3c21149d99c2200aa010c02110be04342ba80210fda18b43ea49a388b2268a4dbc4590da90436079810c8e870e2436ac6b10d5e19bc6368d63084518f62878191147d18b624a850f1859176606585ea8b9f15d42ec45b996d612ca1a0c4351275095666f8dcb0da900861a080f3021a2764010866904aa215a23fc50d1aa50e361278db487170fdc31642b19436093c4d9425584d210d41fe86690aea0464287863d147e16543588ad319c235d41c5838d1a820ab4158847f0e86240c12a818f0b9d11fe0c88ae5126100861fe8669004226c450c8517049e18f2010c43507fa19a42ba80210a1e090c31e8a3f0b2a1ac43578ad319c231b407783851b5611fc3d385b90b1e093c2b589af094a26da4ecc841021a125452f85750fce30b43e74955863e35a22aacd3f0f0d0436026834110ce2b7c1a0810d15ba26ec4ec8e4512aa06445728a81055a0f042aa8e4293b30d040868add13762ef456f856f1446093c7248e4513b216ac22586290ade19ec33389550752379c15180790a4a0d6a086c34117e208f43fa834110da0d0456f8bf118220e2421a810d021236f4338866307520ab45728834821b114c5288bbd023209241268e0f04ae098436781b50516062c6c7855d0a5e14c442787ff10d61f742c58b291776064451080cf021a2e82608c34110b12fce1cc84a31b2d2fc656f83410fea0d04436843506822ef42b78bf1049e19ec33a88591b7a04241248257191208443ee4bf18682204a5dec5170a1e270a5ddc43508a636f467d8cc89763114c42c4ae58b8e273a56fc34110852b6e2b0896495b30ab41d54ad387fa10d454ec5d70b3529fe0c881da94bf145c287899c947f165463f8dce93b32b7456489bb1446276454049f187e6211a4ecc24f1539273e2928c8688ff10d41fe85950d62198423f83a50712397c6a849518aaa12122b1c9f114161e9c156838719aa0f021a0c241047e158c1a0804d13b225440798a9a92a3158c1a0804d136a287456c8ac312a2093c2898571085e356a2b1c5630682217a4c5c38f08b2108a2b1ca43068203cc12087ed047e262c53888510ac62a74416456390a215bc538850f0c661a2c32a863b1402297c4e7831f04b213bc2b1826f147e073c53f4a858afe0e3c22c8da50b7529460128e3094070644528498b9016093c3f6479d8a1a321c54245bd9b2216ea1a0c2410681157627d8ce30b790d060268a430aba0d044a1885301e620bc3ce857110791e7671b8864868338544a189790f3a093c4c589bf01e626641a084ef12f91e760798a0309de1e7253fc2a90909294610881da8abb15bc0268a431286157452880f308a62b4c56d831f1c6e346c1278a7e95b710b442084ef198e208a569c42d0fca209c12784ef071220541fd82ab17ad2a7618f8bbc94ff13943f84a518aba0134521894301e629c4415885701e615bc3f58839049e265e15689f48abb290c0268dfd101203cc229855d13f2281c2778cc713d1157622989430aba0c7c68d8a510ac213bc4cb4a5189ca28122aec9ed09de1572522c55b18e9290e2258a24947b10d469a4a3388a63462514c45308aa2112512c5251b0113ee24a84fa944336c470749f5993237da347c6290d1d270621a842d152526e61558c46936f128c719499787f620024bdc633092a36fa262c197098925e650a824f135925b670084f892a70ea42aa8df68f3b10d44fa89e506822892371c1910f39158618f82ad00fa1b8c33281090d362fc4126455d885a250c2b0882f068227944be855d125515861c48571085a254c40a87e30f961584400495387f633b24a1cbb115091e9e4b5819112411e76156807d0aaa12da3b3c2ad19c91d661f283e706e211923a2cd5d102d1b76730881c8cf7144c608463d8ae210d46e6462d8af234e22fec63b1a111576108855c8bdf0e6417482a08b731d142b68c1f0eb115762b8824f0ab9158612782110abb1aa46448cbf04ae1d3c72a404d89da0132146c36d065d0136026828d01e6171c29185b3025a34ea20ec3990ad50a362e38e22809b13ac079828d009a2a844cb8a9f152228042b68513049e137c54e841d1b8d013614684eb009a14a4225855d15ba288456389b90aea1d9c1278d370b36254c31e86710d620844330826f00fa095c15185b90491157614684eb009a15744d58ac90a26137c7128ac48abb10bc2b88529089615842ba84df0aba25b44f18a1f0a260ffc69b86990daa36aa2aec389085e15c42f7851312f626dc1ff8ccd0d6217f45f989f30ab917be21785710bde0ffc316897a8bdf15d42178dbb1a6e093c34c86d51b5626da2b0c9bb1446144c12786a909be31b434a8dab15b50a36079856110821584275804d01e60a3454c8a3d132a100428984df0b36) (q (ReplayFast.packedGroup 6 0x294e12b8c7082a7054c0824a3b888a008424d85231476292e2258449097e271c0968a3f846a092251dc773048528ae05a8cea93a7209440e88170cd2206a4c8c0a9044d1dce29185c71496171c2918d2b0ee5260613d824884972ad41258ac08ee7171c29187730b652576148802a8ee7148c02087510896148c26f802101de08f424d8b9b083604b425f86a705220a3c124859108de343c3b94775802a00a45cd477387860f8a3a8c22103d901060208523026a354a25ec9911366267c4e9898084db0a74195404181e60102097c9bb049e28aa020c523174201040778071025e12fc2b2849d093e03ac25e802a825f03bc2918ba10082137c0388a3b12ba12fc097849d093e078c0df80eb026200ac64d841b0eea000c3bc87510ee6150c298826c9477148c5d08041004228be24d84be945729c45408a5315422b2428c8e5a9303331c4c04a29849e391a097c1e7049a154409785b29447029454744f98afe13e2505c20d0a8528261b882f493fb112c193835093f72cec6138303185527be37c802a869b28fc6608a9884db2f84619826d18e10106079834d0a462e84020802108de148c09a86208083010404782d50d4e04ac1248235048527ae71a8e2e81cf039c2b549d781d600aa1ecc0b705e90f461ec83d10ad51b863708e3c93a726ec22989b29393205c1fe881c86f710dc1bd847a8e771cec4e449119222204a4e6c58f0e71263e538898f1445272e0478dd89387270c4f58a0907f6288a4e1ce4107fe0ff44f1498f9386263a4e4ca8b08b22a423a2ca2910a2116442345cb8b961d124e3c0430d4e0b524e1ca1b08a6288a4dcc4451af926a6071856a933b112c696498f93f6286c5048cc713d525de2298a99149e29e44b0c37b12ed25764b0895c92ef0a9c1fd8c4a92c3126c29081c50a0a388c2a68de892bb126c29081c50a0a14241b7832b12b70a4425f460f8c1e0de24a0c25f19a524762228d32922320141f98806921f20e41f988448ecf15d469046e390820fcc42646658cca210a191cc8d171e0c8c64a46e18fce0ffc3f1467b87fe20da33cc7e707e61fa2338c2ab13e9199641283f1109d18f65d48afd060e2e9a2f9c3e71a460f822ebc4951be511fe0da847e8ac3335c18d44f98afa2afa23fc31d09f90ac624a84f8809b03cc026424b863e29ba026c5f3049600842e4804d088a08f423f89cf056200842b085d712c2272437189168baf0e2421786708ac329dc4eb82ad087619e463442b1847a15d401085c9139e26744e98a97128219946348c2d0792157c31e424b892a00842f985c9009a08f44e7824b05621d9c2b0842f0712175a158c5c9139e0ac42b0842f071219c43ce890c8ce317242bd83c90b2a18f622786d485630ac42e489cf092a15ec31e86e11261092e01085c9139e08f4338899512ba260c218831f18d2092c1e44671804208f4338867b121e1e762ba863c8cf717244e7857b0c7a24bc218831f07921654125c44f0d62092c3378b468ce308f44e6893b0af618f22f9c04d0be619c433d468b885e10ec53b4671804217144e7879d0ce2263c2ba82ad1aae26c2338c68b0ade093c2ba8671049e29dc21d8dcc8d1727e42ba82ad1aae286233dc56f14be281c4ce824f004217144e786651b9917ce02685f3004217144e7867b0d16166424a8767930e1b861568b928d17143c2b7824f0d1610bc6e6468b849e1a2c2ba863d12611a2e287856f08761b8233dc0210b8a273c345867b0aea18f4490468b95b625aa33dc5610aea19ea2f9c04d092a00842e289cf0d161d9c48889830aea0c7c2f9859513361ac43438df309ce25da488c5c5139e244421885750c7a24ba488c24f0a1e15bc6e64767932a15d431e893a8d17259c2ba863d123d175e4ad85d718d119ee316891c8ce310bc680466594ca10c454b42b18aea18f4488404d809a2ef44a1867b0d160ac44e18ad5071219c45338a2a85631a2c0268bbd0cf60ac44d48561132228e415587670cc926a60268bbd0cf62162158c021009a2ef433d8a670d160ac44c5c171088a25462048d6c8563250c2b782b10ac226444fd824f0ba21a0c6e78767832224da158c56f056229e4370c5d10cc62b62345c04d177a210c33dc021088a1704205848f02e2049c5f8467195aa0e2421780210b9205c422283c9091e113c1e683d30812288452c81090dc119964a8807c8cbf113c246465999562fd22b1c445144901365de804d0ac621b453388350ac20ab44d98ab5070e0e8c332868b078206444a74563977a210c026c2410ac62fc4084894309de1964420842f196e01f432f8cbf131601344d44659943229dc55989b1152e2a1c21d8b288ac72fc40848021128608fc2b184ef0ce21964217856113de26144dc8a2e8cb315bc52d89fd132628ec4e58431063e093c33d82a904b211b4644865903a20d12338c56f08b20e3c3b3842f0ac219c23b3c767134310c44134767871e116421186750db220142408b6b12b9158e2b78563151226845058a69087619ec3338ad88ac711146be88390ac610ec4154563870e15fc2b18767130d158e2b1824f17ae2f8c15689c697c715bc2b1824f04b22f5c3098a87089e2f8a5f8c021088a35f46f782488d1f1a3c0f04bbd8a4a2eee0108ba18b8a292e22285b2809b0e242b7804d0556311c1d1824f0cbe398c508404d93d2) (ReplayFast.packedGroup 6 0xf9c06f85f2999b07240c64c8785ae16743534295892620fa081c393077a010c16b8027052a0a3c1f083e702b637ec0814a2f8a3e321a28ec51d145d332636d85ba99830fdc04f493f886e380a2a6c5c71b09151e2a685468ce3143c3384383870624fc49a4bc59a520bca5e1c015004a03da49fc93f07060a9c4954bc181de03ac1b34b1180861b421c1c383127d282e15689528f23038c3c845f18be2282c12349d99b3e2762587cd4d1929052e070814b022d03460688b0d807e024a336cd2905ed11de2e28d848843146428a89ac823711dc3368420821f10b42298daf084502fe05f810f162206b45e2410f836206ac58740bf97862c340d78bc080ff00d405f811b00fe043a347c68f096532ee29081c503d50a7e14f8330996f111c5124c798a4a171463c4caf8a2a143c53b465d8a1e1972648c53914952ac629e8c90907f0ab407f425d84ba20fa4f8cab108aa2b121f7c5a110c2210c1f7884e8b4316844f8883a8b430ff42d04cab904e20b41fe8834968b2d9c5b485b516892d5e4e4830d16ad325629584be936f0e3c4db4c8d8a3e140a644c25914510e8e1c382ad08760e8a63fc24f0ef131d629081c50a112a867248e39154116b62d785ad06a1272e29689ca870303841c04325864a147c6974c5f851e0bca2fdcccf034900f601e85fa8d830d7c17f86c096530a3c62f41bb9bba38420a7c14f037513361b68b28819b03340fd81af060e001a263c4cd098d317e18982de939327245a783071895272617f830316c1185e71e89c90c2e100441d4c578f6a1eec1fe87c298a31fbc627c519105d311e28a87e487ab0f541e7856a985b2a043fa45f988960d420c4c029031217e416d4c2b849a05541234c1f8faa1f240b187a8983b047c6f34c178a2a25d2441c24f04a2220a608c0d700c52fc61c98d9697db189c0ee4be9870e0fcc1d242cb8a520b2a5f3c5c51b192f8e2068d6c8597111c165835897af01c403a8cda92db0c7c288896d08412cb62b78b2c975314b46434ba7871e108a306c07700ea18325d2c5271b012e8e288843f0ca92e6e2bc8ddb12ed228645084390866284a5c9c36f0655060e0e28183172307ac0698092971f386c4768433158d2e1e12984390ca92e061568976868f14541a38ded096d191e325864696ff124c6e049f58a1e27d212ec3fd10b906760fc822d04ba06725b5c58d047513162c284c4968f02140f64b3b832211e2594c29d06652c6e6ba8d5483e300540f84afd861a30a257dc44705960ef257cc9cd0055256e153843b0a2a2d8a2efc15712b504ee0a1813b15f100be01781b10bbd2b6e229837895b311042018ad580860ef2564cb1b070e32ea522c38f1b910a462508290832718543088192878f0e4c1e343698a7234ba003c369000d16de2298c6d197e29142db40578ae210f432a402f805e015a55fcba515f60c245d1413f827e173a2efc5df0429015e0d88056805b00b402c4ab580f61fd2102c0270026147c28e82d6830f17042474153830e08140d140e581ca054a17dc36b052e0bea54ec169097d2a462288d78951f10e46d1425587ee0952545c4410b8a103a543c38707e62a72139c25104e52a063f683fd0fcd29a633c87f486b7111c1ad4a5f8d261b5a52dc39b07cd0d86066836119b9294611085c7050525ee2b6843f04a2373232ec56f12f518c62938d52870304ac08b4217819a085c1c0865d0c61292e250864c947710dc32a49ef863a140a4f3cc9901fd26ee2298742933f0eb42b5464d8a423512090c2510241135e221864c83eb07d426b42918a360a424cec08f13390ac628782b089f7143c27d498f888e29421e4c5c90791232e62788ca8c3314b430c49778a1e37da4aec5291acd0d560148da686a70d542d88352800b015c002819a8ef315bc68647758ade19523b9c4310ba11dbe0218cad01ed1db66a385968e93058c21c84768e73114c664435980e201dc1ac46e1820218861f38a0907c917b611a856a89f3279c29889e8808315d427c40038006010429181ed03d6375c3b981c101de154407585b30486292c24e89ee8a6f10dc29b44bd893e17e220ec02b02260922194c58f08390b567038552825f09240a78d86800703cc0978523174238f4194812f14760104010800305aa0af407580730c41000e2f6800307fa1dba194c12f0a460ca45d08e3c8653148c5d0812f0ee6270c538856d0dc2185c12785f50a32209a16ac52306b504be0978523174104be079812e852314e428241d58b161ce2097c02103aa1de426f807300821dcc51d84bd083603bc07585230b66188414885510a920d6c237898f19e60ca4097822f12ee314462f8c3118b6084417f892c85230af4148407380e601d4126429185aa0a442a4846e897b03ac3a484bd0eda188225ec99f137610d4291835b09791db615e876c8c4303bc24d85230056072431085048edb267c4dd8435097907465bf8bed03a22f9a2fcc5230ee907560ea8020845701dc4ae41d58b361ac43308a3b0a4616cc24d80410a92141403a81d506b617e411582a30eda03ac0e4802a83ab126c2918a3b0b66152423780ef03a908be232822f12b7057412441d58a46256c5cd41cf839e30745c881d517dd073e52d81cf03ae2e1a52dcb8103a22fa23b6c5ed000601f43b64227814202ac113499181722642030c03d00c1))) (q (ReplayFast.packedGroup 6 0xd4a370c58f0dc1305e0b1837a9813127c51e4a09893a28225f4ccf306a52b4e5698848979b093c128888c95bb2b7442d4a3b8a2a28ea12dc1c51799085e12d821697a710b44db4bc1887e298255bcab715852aee217843b1261232621888c88e772aec689421f872e087a1bcc73b06f12d5e131826501752c3e29381ec86ab005c1aa4a5587f21f4251ec0f5161d114651e845114a92d265d18773119128f6228851114690b5e51e82d7169105ae222816b1ad92a3e1288a8e948314645204b55886626da587c0ed00552b4e1f9883c956310f421788e081cb0924072823a84ab095c12a4a2d82c61154629405784a2015a455c3990df11c1607080f6815f0e5c05745ad864e16b2381c7050e0622b21c5c38b115628b2548c6cd048d294e2978a529493093c2fa4a3181de3594089853693af113c22089d693b3100c5a449d78806121a4b1c2530ef125062238d84927f14542fa48978886123a441c93f08a6116452447918b9233e23b8c17116ad1c6e3b1823a8e2f15bc6e0404599b60112389c43917f51c3e2158d84808b1124022470987261be2382c433087e28c2381c43111510f6605480b702e50ca61ec8ce880a3014411d401180220ca222dc01108b51bfe0088b0e8df700443c8436780220d9a37cc01115a51bce0088bc08ddf00444ec46e980222ac2373c0111a991076008841c8457004411546cd802225021bfc01106fd19fe0088cf086ab00441aa460380221dc2111c011044505ae008816a8bd3004436642258022089205dc011017500ae008802a872f00441cb45cd855a205229bc0e70c99136e441889704a6258a232c517182d114628a850f146d0e2e21e843b115103fe21d82ad0cfe15642ad8cd501fd0df64ad8d54867314b404781ea84fb072412341d1807e025a0a7c0e70ad504160b1881c81cf004426d40b3855a277a058c0850c6902be15d8cd0814709f40a74095802203bc4eb405181ce0412008c0110482014200ec3031811004600886e8803314a42f440118df2004438480190856025438d83f70af2330435886b90cde1a0400e844708921bec373870508a20e2c6338a91196a047419c8536812b1c6c0088709016602bc381870508ca180c20286690dfd006e6008b67035a306200cc051003a171c16e8d850162006c0e580af003203cc5ac404b86fa1732022cd85004100760088709003a01141f6804a812714946a9404b8e361bfc3798c690d6219845aa8704808b0044384804b00220112025c71b0dfe2fa4381401d847a0142008c0510b92007416e805109ce17fc11080b30162028c00884450886024c31a8542803b006402580510b9216cc63c8d710a9e004400d80b11b0a072c0518095003a02cc709870f0dde06440e886fb0e2e0c7c382416786062f4a02ac5af0aa5014e2e28d7080a31be427786f900aa014c38d824319fa1abc63680511996113c63e87030b1e180c0b3840918e61c243828a4d0e25014638d8c750e1e1ba467e86af18da1ac4670868704ae0144389824704021bbc0e287171917143c6d54c7d8e3633f43578c6d199611643824c7589da1be2629c3f718f919fe28a867e93cf145424989e697c7113c2e7440f8882103a5bcc441090d0146029805116d6090a57cc1b1165d1b062208be28c8f115458042b591be116446b42858b8a154a01ac33d006a0bfc14286c10c8e0ad2356c06900de2de2024c06b00910ca61948af886db22dc46288b9076a0db21afc25904a21ab21aec35f06c60d74629437586ea11a2622c48f02a2121a583c5c10816121a2b0c5611ad90d3e1a78ca495ef31d41b7864c827b10dc6b5413b82762c1c09e8af69887148425481c30a0918d60e2863497f715b46814a099412322a455c43f087622aa347c9eb1049048609084391abd0d5e127851704220644347414986ae05241a84b95892637ca57dcafb0ad2257233dc4530cf529362be84530b7527d62b789f4915f22bc2198a4c96ab0ff407e4b4d84e2341c67e4a099412059231cc2590c712d261c98d8a963710e45ca4a8f82c62a3a582ca050a62281a3c0c78110bd2b662238cc292b714544ad41418afa0502517ca2f193129162188a44809b12b40264a478a4a349a016c0bd00591d46293875089af170426b40d1826203420a5c12702950da628d8368947b0e4c56c435580460d521b6c5711ba5074e2b681d2845f0db4117455d8a1e15724a9c50f12a5066628a81988cf710d466346658cf619924e4c46b147924fe52384551499116e281850906e6116a180c15701c204b408b419383262724184830506022d320c9c193127e0c3c1858b54927f310c1888b488327064c622420b8b8a2fea0d4c20b03511e0658288108cff10dc15683fd163519f6200893f0cfa19fc34386b30f0237ca081c4070205336e2938d2a99332ea40104c7d99fe027a62ac449078d2fa62bc83fd086a1654358866117d109ce0b18272988306840c64b578b921114247495b887631022fac56d0be9131624984c48ca715bc2498515193237ca240c5c50886122a139c4810ca609ca0ebc3ff12b5064e5ab8c54806706ac0bf81d70066064a0a0c4971bc504fe0a0813e9483094c03d843f18fa078240cc56f0ae22902136c58704da15aa36ec4ed000519ee36e83f90cf51b7640b83f31031172e2e586dd1075334e24c8d96999f) (q (ReplayFast.packedGroup 6 0xc0c1868b99001227ec5fb8c5900660cda19ec27b020e0374134833d167e2d442da8b52867b0cf4116819d035e06b43fc8b7c867b30d461d8c21019a30da17fcb4105fe2d0a191c6ef09e1074e2e48d710a8a13c426e8b1d091d037631e8b3d01b9060648a887111f2245c48c890d087e074a09dc525064503760c08afe80ff2c245818b5d15ea2d3c5b3833d02762c6420f80dd00fd0fd61fa868e924f2ce44fd82ff166d21be52a87dc8a73131c17343f593d60fd219ecb4f15ea0cf45b041b1807606c411e8927048214e4437492784fe08f40d88241124e14e629c859109e226a624d85e90a39249e0d8886f03622f0c1208665082e08f42e389091b0a10ac13c824901c20c0407b848d008614742788369192e064c441801b124d21be28d82e68c47146c29c82e680ef1414283807701cd06c601d8bc3036221bc0ba8e0f0c46087412080e103960a2c20b866501ee02e40638901002e31e41798c750326249a437c1b1178608f42e38241082e199470780e101ee00fc484821d0506240412281cf10de23fc21e834e843b087413c81cb048d24266828ce7050524064808e19164a06bc5f74901980a2be45f245e9808626a2265cb2517fa0c1c5fc447188e206b41868bf4869f24244808a8711fd06f602182d88363171c0d8827b05ba092407081bc83631d446e1822114a218c4120842b007e105c33285ff01ee132c07184c71c0e17a41a7848d0326220c4938c01186206c45b34b1d85e62d246504afd9942031c2a1492995fa30ba2eec5dd165d249e4948927150e24b22eecc0b061a3052062cb2f181e0c1c60a401d803a031210ac027002e03da0bace0f00861c12063c0a7016a05d2002c0c703e6085431785dd0c9e0012579c4d11a52326c5e244c396422c9c5758b1d16462c7c261803495e32c8459182ff163d007600e830d060e301a00ec01d18192bbe5778af305fe2bc259ec30d06062eb20facb61167a07d45b44b4986e235ba1fac86107ea213a338c56f0ce12d1e22084130726161c7138313199d29f63738dfa946f28dc53a842d14f9291e63488c093b710dc218843f11bd15862d48b4713b622da105c4430b8a082c5238c4519ed033e2208d8b0b8a2a2c2b08c45019d27ce1fc8848910b221421f8431111122164428433130d1e5e43d842f10f10ac63438ce112ee27cc15847338e6610cc3cb43238646082a1bdc8eb08662b121b2c87d0866251a159c78709f60a1c1b282b2854b10041bd8cb118d5012e152804a886b1a1c33084b10abe0ea21c3c387086901c603a807103d5282624a8a091a412d1e2888b4881670aa40594a9b97ae088c5a380ba86db16941b649c194522522086ca9b1382043217dc2fb0635341e0e08d03849a30ac6c44d018a1e17d267fc43d085e1ee267cc59309da199249cc62d12712ab6219882a91af235c2198aac99e320141fe880a99db1eec1fb87b699d70b1c08a4ce590520fe440a4a318a1e28c23d0c7a10005126624c8bf099c7164c1214b9b8a462f9a595c197028128c6288882e84570a2411589ca941727b418f89fe8903057c24042d78b160e4c20182d694130a8c23f499d84a2093c443495d8a262e1a165c95d0596302208ac0ed01ea1bfa00fc01f022925ce24c8a088ef701cc51840ff87fa03fa356c06b0d5910d621a877a83d310e40f441038b0e040a4b6c5151415046e216811a92d315a47254189802a06224b3c43112d9060e290818283f70fe45cd402f818e00ba003c1fb000d06760a3819c8dff375c37f447f867211fc4ce49658f7a2cac40643ff900a0ffc40047af92ca1ebc12987e0913b25a4129889c92cb093c12887aa9137259c129889a913325cc44c825312c925ce127825111092246448897304a6229a448c24f04a2224266ec3f91099336e2938be699af133c1f14a7b9c2a29ea16dc04305b5335615582a9104d331e1fc88491a422132176c58b05da0e4c20285f2997b2f342444c6180e60dfa544c8c708662a2254fcc61153d32d61f6848f07dd2a6e4e08a9a953f387454f4ca5994a239421888c2994b10cc21f8a76979b0ae451e4bc1872a0ef25d7c393199d0e561ca8a3c962b21e412988fe95cf093c48849bb8b5226ea466c99904a6233255bcbaf0ad52ac63de8a9384a61fba52ecb1510b51e2e558883c824b16543c586b1041e181c09281ec93e332d421f8ca486db0ed41b6843f13b710cc52e48c9919221dc218887a919310fc21989308d4b1a94468843b11851a9621e843f14c90db62d483b511920db20aac1550d49099e1238c2b04cd27465738ab6837f044c0154115848e09240df8115017525c665e8a6108622a4a4b7ccc712dd1b7e4f884530dbd25be5e088cc91472f344b788a2914b25c4447824f114925c6128825312e124ce4ed83fd13a104f609e8933087221da663c43d087622fa3fccdff0ff1330605a81cb18fb09841234c7598fa10f463a46958da61a546d54a37886210dc562497f85a20afc0154975946e25d4288897e946f144c28c8a3685df14b468a42d785ae0bbc6674cb591c210c445f496f84a625ba652c43314e527264e48d35085e26aa4d4c9a901ed1b861cd86e09933335c2474c7d925e10fc43c4c75887621da639c52b03d9302624e8c0898d310cc21f8a7482bb10140ae83e488f7307c23d87d482bb05743ac4c5385f6) (ReplayFast.packedGroup 6 0x162c2608281047a09a40b4800918f22b6420d8617162205442b484dd07b60f7c5a289d3020e1774238819d187a0c3461c41699a0a05a45f88bc28013001412082210a9e354c2a584f1000e162c13f8073047a05fc0c084dd0ad21284004418189920f520bfc58b028e05442b484dd089a0f6c24641518b16329c667414781da03a607a8708818f2fa41f1409787860e6c36783e280ff16c429c403583aa22ac015401d89422fc2002c005003a006400e8005006a001c29184030b921dbc25f85690aca12746b882e708fa120c16f82831a1e0faa01ac01d000a08f400384df0a46011c25f8b9b0edd007600e8bc3000a090400384f10b9201cc07485c90506188c03f85270bfe14fc12f826100fe180c0f685ff01061bec263401d800a31e40028007047a090416b84f0800b001400e82cb1786171c29482410596106c039823d000e137c02384bf057a00d4167802b0aa6037c1f183c31906054414140478ad2159424e89730652333a01ac5251652154a00ec5c7003900ce01382d8803b03a41418d0f0482007420d823d178600d4002800709e2162c29282610eb225a466b8552803b3834002c0730482001c002841b0d5603d400e80ed012d00162e3800501a208f40a680c704f6090413480330c2e2f0c3b780351202011c639851d0396073c47f890511fa258447d404792020e0c5a78b970cb2312c61c8bab1852302c023806903f2051c11683611216243448989190cfa2452019c5c700e6001c1c980ed01ea05fc3738033077a16c425f417f81ea03b400380730482025e38484f0805f1f7420087d4800b0904002841b01ea03b4003839300e605fa002c2831a1e090411e800704d2060430b8bc30ede00d44808005007e025c0e6802f070625cc64a402f969e302c6148bf503e600ba002c2410c2e1dbc687800704d200144b9819b8a4612fa002c90109e20e0c2608b4f181630a432c8004830303d40768007072601cc120817f8df205f62788d7107760072003c03b000d041e5da85e7160501ee13e8020800f0904003810701e6001c001807b0b8e330c169410780f6001c224844b00060b4a03dc07b0482001c079841680f7171c03d8d85000e0b743b8802080f7001c2248445082a01ec00384eb000501ee12084f1047a001c22484450b9604d4096875100421d442258449085601ec13c824880f70a440a98901070619641a740078076001a01ac909018e068a004c07f1b66288463e8d88800f09040d8800900f6001c1fa8441006a148c6994035836209041fa83b301ea1104076807309e2207c1b38e0d030a11942b584c30ae6209415187e31b42377a003c07b036203b4039800705a20afc01a802a800f01ec00481b101da171c039824109e2001c7068d850c62354c07a83b3077225d42a7837f0986134c480407b8b8e09040d8807b07da0fd42208d330a9e123c074c27b01b901ee0d88073003a00240038d530a9e090441281b1048208f470686310b8e36144ba84c300f6106406e825704f62f8c09940dd850603160a5824880ff383c6608d8880f70ef44808153049a31f407440078362002412084f101da01cc1db83b10302001a00ec17d0b69001e223844109e211844418c0116ce03d41d8809706ce131c5ce856b18c602f426984d11832316c0d68006801306c407685c700e60904004801d07ea110407a83b305ba171c1fa84411b0a21bc6b884f105462b641bf8de50ae6331c3fa88670f8620d40c8843f00f62bac1888346803b00240d883b90012171c0d88035003a0eec16e40358b8e2b640f88033877635c200ec009036203b4039897f036201cc1ca85c715b200246f2823d01da041c120826909e2130400e8d8515aa354c015854f0a8a0a3c35384cb09a62404062817f066e185432786110c5e07d417284b9039e072c0f7820704322afc0ce8c22803b06c41dd8009848206c401a802902fa13c4252800907da0fd42208d8b0ace2f9c0e984d5032500260d885c700fe0edc16e8035036201fc1db8241083231e42e38d8502fa13c41d684a5098208f40768107083e267c263854f0ae6134c268801d001200744a18015012e165435886870066037400e83b704d206742e7844f091606360a5898080ff090401a817d09e206c42e3807f05ba0ec40c0c4c70bfd05f62918c9280ff00d400a81b10b8e2b6404b802902fa08f40768107048209a427884c1094a06041d88d851aa60cc42a7819309aa2c74179818d0bba24041418371048a01fc49482e503e618040cd418189e212942b584d1032500d6039824103620e5401a83ed1b160fd201ac241036201cc2da84f101da00d40c08cdb083100d612081b100e616d427880ed006a10640c0c0f515e6064a01ac241036201cc2da84f1072a03b411e80f5147a0d9c63c803517ce13c42a78af30ad6134c00e80098fba06ac00481af060e27ea01ac5c7088236145f38097128613c42ba85950d621a1c1b384c10b8e153c2a28af30ad60a84269801d030200ce01a81ab006606b425b41ab95e206ac4934181803a0c7408380dd0882060411685cf089e122c13d833d00660bfa2dac523097e127451e44c3924a23ec4968875087e094c2fa4337866e066c0f98c32806b007401a8009006606bc1838c26806b007457784c3035627ec59b80351671107e12081b108320edc6994033803a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac19b803504021f9a0bac8bd19fa1ac433083a512b6157c0ba8c8103221f920bac06102fd04ce45e817f15620cda06ec0dd026633f43588061074e2f0c63a85f5162a05d433080fd0fae256c49840dd81ba04cc5e1817587da0af423b817502960c0424640dd81ba04ce22281710266113c0fb82570f22153c48e40dd99fa1ac433082e500c22f0c10a8cfd0d621984002859307720af423b80dd04fe09e41248301091a10242c88c8f0ad612442dc8191061903762e4851b075603721dcccfd0d6219844b78dad119a03f4470825313590b9603081ab01fa0b9417343ab84ae397463743a78a9614fa0bfcc5102fe311a1c1c52f13dd0b462b6859707062fea163c1c1043d0afe41383f3105108de21f834480c3164c36e804f89be01842c9848319c603e402782cb09da31e420d823704ae08cc11a81f7007608542698c9512e60bdc0c98882846f092438286190aca0332027c0610906338c2c9804f09da0fb411b84df01f21dbc3328c950b1e25cc11980cc809f01842418ce30b2608dc15f8c9509da013c20d803b0aca137c07c844d019a0b74119855112e624041d387ca809f018467e86b10cc20afc64a856509da08dc0c184df0906338c07c852b0b8a0614066842b04ae31c42978553041e0b1c1d580fd1ca6013c12888bb054e22b2163cc71160a013c12888cf0a62234215fc061046e08e6276876e846f14ac6eb80f5022a0dfc0e081b0835b300460c8bdf16ce06b460f41758492260412b865f03ed033638d824880c301842c986dc80c3158403080cd0a3a0f4a066cbc3019a05d207ccdb91c15033602189a90e0a28fa030c06101ea03b42b9819a80c3158416382d100c201cc1bf80ed07760ecc1dc8cef14fa08dc06685231ae22f9c2a88566819b158416882bf00e60dfc24f83b30bda33bc11c8237058e0e740768a7d07720eec030823d0a4635c45f385490aa205dc4f58c1f019a03e22b9c0730dcd159e4f589008ac3164c2acc4830485152e28a851711f914e62ba8cfd17f61ac429f87790a2a23f2238ccfd0d6219842d281ab0a722a1c2af8471130a0ea415689a48a7f241c28c89348a73165c54386b108e21a1c4d2883f1309142e273800489bb36141d8814e89a712ec2f44261827a23a41308191110913466fd84a91479133e68b83528997148407380750361119623287f4898f216418f8834887b10f43ee44c384a22c6a0f1c1e306a513061fe87ce8973149c54d44b7840230b219bcdad066e2fea250c87f10fa21e407f88768437149c10d8552893b127447384311189127621f843314f1122e0c88106890713b40024473855a279a238c5170a3229aa232c7ed07ee1fa221ec7d507ee1f4220fc797086610f449d42619afe098447442ed81da0bb2201c1c51a050fae1078b5e840f11041038b7887cf15bc35a43d397860af21e1c1c303610ed6068848e874f08543b782f70325059e03981668657141428384a706550e5e6b2812b1975060e0c1803f19750e0e35283b50d621acc2b0437f857e28f207ccbe118362da45dc8c3301f230fa066cbdb17aa2f1c5e580cd163102be07a80af14790d862488d4e86b70a9c15588be869f03b407a802b0d4e2f02103ca23040d0d26531842f087629d21a3c559020d0ca6194843d0866265217dc2fb06a10cf61c48a8c866f15dc2bd89328653221c2178888861b1fac07e87e681b701cc51e851f01b50c1e3f684390f550c1628a85aa85ff14643b942859c0e0a12173c42114e50b960d585150a2e03f44c342d79a06062c15e42cf8ade2dfa15ece0f050236220b3c0ed01ea0e540a7405580aa0d42061c0c30bc60c340b342a18a4a0a46160835a850302d40e58c2a84f70ab43b5883e84c32f7451b415988e6361c0ac824884bf177c1808d86848b0fb4026422f99e61b1c281415182a21f0a116cbd117b60c3458c42258a3222fa10ec8170b9a207a10cc2150379081e6228173091d07e607a816883eb10bc21e88d483e702e458541ef87322ffa0eacaab0a622aa20e9c1d3060a0c445ad41d396ca0c2462c41ab8356145428b8982839f119451a851912f906c65c881e68357266428c8a608347267444d419d8b62121a0bfc517189d05f63f387ed1b1e1fa20b4c397197905464308163102504a630686e900ed04160828800820f15bc59840db857616b468a409788e61afc124408186e60dac285407f99fe0e9a023c60d002100d646782531335001601d8004801334a41f34007880611042474005800a09040018047000a01cc003803500120f2201ac007000a0904023827900e6088401a407b804209240968d84806b03bc27886f300f600d2023c005008e090400140458b8e0112023c005008e090400380f308361e442e48171088a122c1e683d308ba11dc0cf800500e6090400386cd1442036c08980810df213c2023c00504821dc427886230b8e011c1418249004204a416e4047848213c431180050ee2011c26785ff0041011e12085c709e2188c00380050ee2008416e85ff012e01fa00cc22f07c5002622f845d04490016004800504f20a040398241047a001c0838bc302d214a400c8d250836137c110854b02a2011c1a48da9048d05a60028007048201cc1408009020e1dbc28e8bc3044208720a8c4df0a9e011c25f4107893205f2004c0050482152c13c84f1000e) (q (ReplayFast.packedGroup 6 0x2ca0ebc2c1019d063615e8e0d178504f60b4813d0166147c2e38d15000a139c6f085a90b4e33f435886610b2606341298c2d0619068e18e8d68831b1ac4343818d0346114c36a855f071212cc443819110f1068e445887d040223aa0c6c88910f60804471417595b60e0c6f5414386ca10e46fa413d827a33f435880b3012610ac3bc814302d317fc297825b18e1050e0598093088e1f9c3f586690fd904f66f080b2824b115446a40cf881a033a074c20f148102ce0648061016620ba064c0e90032018405980c90b5215d42cb812504a223644db88e0824b15d42cb8a0d136e2852074c061016627c42fa80c90a22146409e8019016601842d281430a1a169c2ba80e914ba2594702812504ae350c4794143941a28742bc83f708aa2594580413d8a2203240598061027a060c432413d8aea14345f3847081d316940598061044a26d451689a48193032409e814302d2018405989f101da17d4128807311e633f407486b10d5e3094478416982860324059806112de17d412887bc828704f405980610a22219209ec0b30032018409e825d02ea37ec0c6814302d106366fd84a70e6613420bac01900c202cc4b7818302d3228c2fa414381ea03b4265413d8a3202cc03081830fdd032600c8061101a02ce00c82790b5202cc064880304a222e467e89b71175032613c8019016601cc13085a7019209444618cfd0d621abc6708c6d1b5623040a380b304f200642d38261019209444618cfd0d6233843578c6d1b562304343849500c205d427388a8819301cc4fc8cfd0d621abc6708c6d1b5627dc064814713d903262ba8d210556139c4ee40b38032097413c80b3027a032407680f502861ebc039839f04a216a42d3857519fa1ac43578ce118da05a417e818d034634846d582af03ae26dc17288de83af09fc46d41a399da15d446e88ed0f02191a0c6c0731a0e07e20b4c25d04f233f43578c6d0d6233843438019027a032407680f502861ebc03982510b4e149c0d88be70382063401585d71b560d5445840c984f2032409ec01904ba09e4059814302d220440d1839f027a0bf43d7807301ea03b42d485a70aea33f469086b10d5e0abc6708c6d1b56075c4db82e51425075e13f8a0e82d304f40398279034600640fc8d070f5d04f6039827904ba068c07a80ed0166164c00c8061028604f429381b103820e54191413d9122136c09e889c828709e400c81830f5d02ce12e80b3072603b407a80730dde03e40eb81690b1e050a0b4cdfb00e603d40b4818b1a05075e12e8593016601cc07680f507261bbc03084f0831b1e0445982a511d902ce13c80b3019309442d380190f5e060c06487c1031a33f435886af19c231b46d584e7119d0326064818d0f69032646881d7116502ce12e858f0166032418080ed00e603a407c8143819a343c0a14301819202cc13c85a7003233c43d7859b03061ac4357881119c2256c6368dab09ce2812064c0b304ba163c13c85a70032068c1c980ed01ea276415182b901920c046308767144d0c0600e875f09a1068e13c80190f5e060c68181b510220634505855519f90636156818d0ab63482059c25d0b260184059839301da03d40398322816709e42d485a7003202cc1ff8b630346060c2ba8d21140d0b963578c6d0d6233841fb8455136e337c659832104ae36643c3416788b2059a168c9d906c237ea163c2ad075109fe2938367058e06c213cc27f04f217d455687b284ff09e428788330a2e09e40c187e484f309e44ed893e84f309fc49f8431087e15d4652887b0c5a09e4444427f84fe110423b427f84fe14542ba82d084ff24fc2158477117909e6215818484c3060c44c425d8032338a10eccd504390896112888c840712a466641fb804e1b820d5c4a518810576217874282870e4c0ae412184a20482051c203014501260a18048831b10ec4b6417589620aa41ad88b682cf0e3c4b3413d855207ea099c85f07ee213200cc0190a4e171c11085530ea214bc638825701a2294206ecbc915b5025e27388f080f70d1c5fd4019847a006201ac5931955006600284e7006a018403d801901e604f429c87c504a61ea200cc07b006a15d4030859319fa1ac4343800500e603b4079801901ba05d404b862d0402377c0c882a319020f1c248855f0b22267c5e082611a061b7c4b181c90daa239204bc00501e633f43578c6d0d6233843f88593019236ac15183c70b221fcc0b381c91a0500662c980f301ea025c67e86b10d0e15d403085b10b5e10ac09983bb076e340c00c818d0402258c0c888eb11c63204229855f0da906363f88cfd0d5e31b435b86930d6233843598dab0fda1f7c3f587f3098a35a4073838282eb037467e86b70d2623a42fa817504a623c444a8b2b0a9a23ca0bac95f137a2cac2a689be826701842c985af08561124681809707760edc00c8ab10be9006607a8943039213740738a3d0b220ba400c85ee81bb15344a1407b806a00140c686c0806b03742ba80350faa130403087d502660e9c67e86b10ada05d45c3807b094105d647e837d11fd04ce03083a719fa1ac42b68add120e2e1c03d887e806b33f4358868701ba01842c9803515ba12dc12e403581ba15d401a807b8042171c28d807b04f20eaa01accfd0d6201842c988bd006a315c56e8963185900d645e8cfd0d621a1c030813302ea) (ReplayFast.packedGroup 6 0x13ac26f8b9b09da014c11c800510da204c1288a6710d6210c2888531092e15f42b885e11b36352a05dc4eb00a620d205ac5311656297c2c040ad80fa0fb424640ab9036208c18f881480cb23dc473831f11890126263886c800f1714055800708fa174a003c0650472137c15b85230b8a154c27580650146137c11c82b702b6055c05a800709da360c0e98053051a113c2e2806110d631140b380ad088206241a680bb05c22f6462c8c13177e2ecc1ae80cb032a065c0244065800e137c2768d8309d6074c22780530472288c1ba806110d602b40d2844108fa0d3405d82e118b23174062830b00ca31220d2c185015502ee4358a5914720d9452740ab8472120c00385230b8a069426f80ab056e154a055c3750aa5001e2e28d7108fa02ac05d81d50a4613b400384bf12e6343c0f2400783aa08e405580bb0b8a028c003805309d6117c36e84bd03fe13b46568b5883cb08e42e280a3000e014c25e81ff048d075622e823909be171429185f10aa502ee22e845f0472148c11180bb09be0a1205dc45d08be088c29185c50176079c10485528157375c11c84ed000a148c2e2822709be02ac2a941d383a6018424184eb0b8a148c26f886b09da113c02980a304722e840f2849d042a15f405681d508fa35c20eac86b03ca0b84247844103aa0f441f88ac90cd60d7c125c66101f9085605185c5000e11742918ba10b8a137c27680531822090c10a847d0b6508562c789c7042a0bd40c941d38b8a14bc2918552815b02b456040538886014a051c4eb014503160e98c5c815b125c2be8a6f049614442988696814702b405180c4815b13b400282d2815702ac056854285a71714291855309be13b411c852300060e2a11cc5c5075208e212ec835156a1f0a11cc5231742126c2e285b3088208e425f41c7838e364a0a0cc4d14be0502069c0d305a907865218e2b05a506ce19581f31a85054e4c88a2b0cfd047e69483e081f7110c6be40bd89de0012018c49304b900b628b86b10d6e1aec343862502a618743218ddf03c206cc6848031023e00b202cc443088a02ca005c309078a016400585da805b00b405e85e48017192c2fb82e3001603ea082c1050f6109f652186dc821b29c4465810d0b7e28ba086c341154233f435d86430d6218941f5827d0672232c2d285a9042228a412b82470dba06d453f810c87d729c429283eb090604321f5c42b07d6170c55043eb86820ce421585750c5a153454f433994e22724465822b81d603bc11583b706710f461f88582877313ac3d0412982c60944321860b04ee0fac39e40b1838a146c07780eb0ef630ac07381290a8e02c21dbc1c103922ef21d3c52d011608aa1d2c5c9088a3612106c2251a8608343bd438b856e0a140b9435f953229e41538a4e822f009c0148bbb022d0d6e11f800c81f303e4072433f888a11da140c511176d081e002824283cb295c2988a58839f328c1f141b1849e35620d6c549197106a603986ee834f163c1ad823a831b11142434187863a10920bac57117d5054e2b785190d0e189432a8ddf067e07820a5c5c5088614940c68552825f1f3c1fe87d482431ac4357866f18da05d2006c00504861394006401b84be12340a5812e801b01cc01d80050486168c002801b001a090c1d280f5074e32dc643401b874a006c002824314860b4c01d800d0b460e9a00dc0050486168c0028243001a0e9410c803b074d00360908005048616fc0a982dd0076061c0cf81350b9610542308883001a006c3e541878242054c5e181a70076001412183a50b3a168c0c381770b96118444181ac830f2f0c10a83ab191e15ac0c184aa8243054c00282430b7e0b7422482ef0a4e03d40d881b5074a110444180ed0b3a1374228818704ae0924084881f0f622074400856f0241061e0d4881f0f62061c40e41a993ca27a427c855c830f15bc2614153800a090c2d181cf01e600ec3e581870b9607940a981a9048d079600289011456264423388830035061e0e78445000a090c2df8c45030e049c6c341cf800a090c3f183a5039e07940bb85cb08c2220c5ef8c01183e06444b241e598f20e2c00284db1032207c40b882108e620520e7c5bf000a32dc0e78703040e220c140892b10ea242c48d8c1f0ade0d7a006c153001a07921d5c5c118f500ce00980328753110c35e42818fc61fdc1c68800822f0a0408b8e0e874f064c2ce866c874b001427582428707004c368416792ae256424b816686fb084452041ab838206aa092c45302490d9e6bd8cc501f90696515899108d1059e4a28937129e059c4ac41898a462a740c481a486cb125c4b343618a62144c688435b9bf20f441ef831a86ab15bc51d4341868224f42178946868310b41a043538f9a0ab43e74041808216ea1a3c847085a211219bc5311a210c8e2b7843b08e50c866d981b0861b1ea421987d2860310e421683f711a909f671f827c85cb070412342cd9946118a15dc2ab055227b215bc0b5016e150a13fc51f059a09fc13042b18a3e0c9c15b85f8854b09e4671427f8a3e0aec4fe408b8896022c315427d93fe10b45004279827a099e572801884c309f420e425d8a2e122a09ec13d19c508960e2826683f3110c160840f081a122424784cd19b20d4a0c6c52f056104f60c6813d0166347400285ff0a5e139c638825715fa29420c6c13d031a))) (q (ReplayFast.packedGroup 6 0x843df84e30f7903163dc895d0fd502ae42284330f6d00b60558825005a018440f40ab823a00b60a5802d104a05ec06e80c5005a209405588230a36124c08285a704a212cc3d886851a8626e463682571036293440e4105892600b441285bf01ba0b742158269018a041c28a881514860eac40e81051036114c31c823f0fed0376062802d104a16fc05588230fc6139412785171042124c3878106818b00b44128269095a02ac411802f018a08fc074402d895a02ac4118593005a00bc06281c5072e300c103402d895a164c67e802f005a1f8c0558823192213c2016c24f005902ae06e80ab0a6205ee272882081570014400817b103e125406e85bf015620740c382510f6203cc4e78817102a206c1c4845312cd061e055881d030e03742df82dd085605ec40f850f0ade197435481b5049a04242db881a8157061c06e85bf05ba10ac0bd80051002149c40f84f3174231e43d880ab04a22cb20c3c005005e05ec06287e3103e15bc2798801049e061c40e8189177a205440d80ab08622cb20c4c02f100208442b787b1148231e440a4187805e20043f184f308d600843d8810512ba17f20bdc4eb01b9052e002880081bb0374412802f19fa1ac4001868719c2207c4bb8b3b0a1e125415187e308fe03cc10e40dd8f6220942b680051002094467e85750d621aec5d18643102a037413b8c7902090376002880104a2083c030881f0a1e052c389881c816303cc464402f82f600bc63c87d4805f1f4c06e87dd032a1f5c67e86b30d6200bc22581a50ade1bb421685d10ef2143c3e280b10fb505ee06e87dd005e06940ca87d70f9a05ec28d8ba10faa0d546bb417b832a1f5c3ee8575005e1f6c69080f306a5037606e817b0f9a10c43e940dd805e037422284ef032a1f5c2df8d850fb61254287818718f21f320c3c7cb034a06543eb82a90e2d03763ea817b0f9a10dc06e417b8b7e273c01740dd81ba13943ec40dd832a1f5c3e681a502f500be01784e5005e061c20f81a5032a1f5c3ee85f50a2e143c3e28c910fb500be0c3841f0f9e06940ca87d70fb206243ee857719fa17d435783230a1a145c63687cd0f8a31e43ea812f005e171c11080dd0fa500be3ea81950fae33f435d86430d721a040d285f50a2e1ea43e4802f183e11ec3a4876d04ee115c10b41898fb213bc3e58005047e06543eb81870f9e0aac20f81a5059e27d428b87db01d21f120c3c1bf0f96061c67e86b1000a1ea401784410b8a06940ca87d70ade31e46c287cd17461f6a017c59319fa1ae434087d5005e06220c3c7dd037e00143e4823f030e13943ed87d90f8e16140ca87d70a1e06942b782590a620c342f041bf837e13bc3ee41bf861a06940ca87d70b2604f411e8cfd0bea1ae428a86810f9a327c0eb87d1087a1f5460f8650834b06543eb81bf0f9e06943ee80f30f5204f4128823d0f9106fe1cf85a90b4e06543eb81a50fba06fc1a98cfd086a1ac20dfc1a50fba33f463c87d313761f520d2c4ef032a1f5c3e580050f9209443d480f30f9e0aac12787c50b520e5c3ed895307121f4a0cac00709d6065401784ed0f9506563ee859b0d721a043ea84ed000600140c4cc1f1af61f4a09fc5790b2a1ae434086511c3e115409f85350a66176423a41878b7e061c4a087cc830f13ac3eb856f09ca1f6427787cb0b7e14545ca8683030e1dcc3e9418784821f24128824f0f521f1422485210b6505ee32984ef0f95016e1fd8439182e0a9c02d416780e62a420b0c43b058d00f601e84ce82b71504192404b86ee012a004c3990011055e21d827a80ab149402a411d89d6207a08dc50f1411043e03981bf1c1d03a62df82250a7a086a065c5111b8903260c3846e818b207c0c887e2805b1ac4108802d0ef102ee0848d6480f303cc03c8411018a03243fa851701750326062841100f21f0c202884f081a218422a83ed19d6219c28a850f106a21b4223898f0a9a0c7442c8813071e058c08d40c580f2104420688ef0f861014427886108aa15fc1f680c519d6219c2b78a8f102621641c7809f0192095c2de811d150903261248a510212057c08740c580f2104420688ef0f861014427886108aa15fc3ee871d0e320fb417e87f504a613b4433856f03222a3c3508da30c26344440983630196057c0b0825703fa171c14180e90bd502ee2768866813f11542bf86a90c2632fc12b874f1a15024e19a80c880f313b40498405109201e41f6859b17a6214a049c093015a263c18e807907da166c35c86810d6610342028e0d0e8a35a404f4093815a0b04049840d05120082049c0a30a3601e41f6859b0d721a04358866f081a10140568447131e374418e87450b9e095c13f8d430126319c04fc8090e921ee2049c7b7068e258c3f4407987da10342028847013e031405d84ed10b6055c22382a100f22144049880b0d5e31b435886250faa379c71487ed0a5e19320abc3ed081a13b442d882d0a2a028c405897b01e61eea062c40d017612a4253870d147902ee20680bb09da216a05dc40d0176139c42e40bb881a217c20288470af20fb42ca86b10d0e11e44bb84af19c22edc18e898f015b03cc05940a3847a09e2032c17b1a2e0bea003c061000d014e27586dc800f2e6c26f84eb09da001c02980a3047221ac36e80bb11ee231445a88d311ce019415382810d32198c05640bb8176) (q (ReplayFast.packedGroup 6 0x31fc4c680c5133504ee4d38a6d049e10c43bc40e599fa046402080e5024226dc1a4843101e6291a099c5150a2e2632072c04119fa046411e80e5114a04843588625136e340c2d28433036a223c4408a0311e1039602083bf19fa1abc63686b10cde04640908e2908b214bc0fb8257048e09246dc810901ca10a42b2831d191a2ef2090c6bb0c861ac431289af12962b2c108824f1452064428b808f84ae36640ed404199fa04842968041011e03cc0998a95070e31e4562413381e626dc63c810c808333f402088f116aa2b2a020c3bf024233f43578c6d0232164c0998d43046a31e402041338266143c09c88e3136e31e421688ea827315d412885f50e2631e41bd413395a22d5447a412199fa02cc0798349136e2a1c54a4119847a203a07cc0a300f7046403d812119fa1ac407c813319da04e463f81430f3a2e3a09cc8730f3a229a099c0930f66340c0e480da81f3048409e8119039a37ec03980f501da039c16b40418dbe010412b80f8824303cc08cc0a30232093c6788119049e048448f89230cd22482090c1210232166c3588687049e08042738a1f140a26ec50b4121821a145c2c981211492270a090c10d0a2e166c35886870232093c09981910f3a377c2dc84910abe04844f089e31376277a090c6b1021a145c6f882bb1076281c4ff851f024104ce3e58df1123d04662ba810d0a2e2fea03dc51700f6064412985f50232050a03dc119027a094c28b807b047a33f435886bb0c86050c450811f82723422081c101048500e601c8004814b0294116830b0311034e17780390ba6040a052c133162500e603980f300720b2415c8c9f147a029429083c2814b03cc2028c9f02020e4c0698b0d014a33a408f82430b0e2d1c3ac411f82020bb470385fe81a704040768039080a0e4c18985f30b0e1d44121403989de04041218221078e16c40388c55193e16bc08082ed080a07b401c831b05d2034c08f8a3c81a707b40698b0c823f00a429084a9038604ea080c0f3031e10142c78393023e0ef456a82b9015e31840808c9f02da163c1c98dfb0a4e058208fc18f080a05b4080858f072616c422083bb00e237ec68381470956005c14d82cd023d063e2938dfb031e01c40b6823f147a1294278418f9bf605b411f84a309e105b66fd852b00e230220b0c4ab002a0c8209dc50517261422099c22d06220622080c3931bf2129c2548073147902be05781010b1e04cc1898a5a82670c5c05741078b9e0542057c027015e03b40de40af873602bc72781fa815f08fc00386aa81570b940104065907e157c0b0404f8156013c0308a5c809f001c05780ab00ca013c08385f513e600b40eb8a30820f02ac4f9802d00ca0fb409980f3114601cc6838106826702ac4f9802d00ca1724099816d02e204ec54583750bfd04ee0fc80b2826727cc360802c815f02ac03088648157019402780ab0266337401680af0bea14540eb8832815f02ac42b8065009e02bc2bc89b70b2d02be0518a1104a203cc46e40ab80ca03cc055850f009e17d4676859300ca0fb4129846500e602cc68380ae815701943b383ed0546033c105802d05523392032ccf915a60a942c983ef009e33f43588059047a244463f85c505ba19e2027c06501e6013a032c90f08620afc055818f08560fb42c98ad30cca14a416184e300c902ae37180ab07421d9a055c0ab1342243a055c04f031e0fb4055808f027502ae05589930aea24e2055c18f07da15e469082a30415013e0c783ed009e02ac0d283f30af2065469082a30b26082c1b64195952e10cc46840ab809e063c1f680ab0af206543e08d210546082c059419588660fe405981d71035013e0ca81bf009e23620dfc433009e2aba0d2c1f5151106560c783f9032a10cc48781a5009e075c40f41a5886610fc4154195809e1ef20c7c0dd0e8a0c0446b83f9115e183c5c7853109ce0dea092c125060e166c3588687171e050c59d806113a104962b6859b0d62049415a818f04a636b4289873a831f268c4d54125824a11542298a3312ba2aca0c4c22d162e0c3c5e74187847e13bc203800c82f71eac3f081630fd905562df8ba88297161c3538b11196e375209cc24f0a2e189460e8774823b044c073851f048e0554282410788822f345e040c58a2a10ec1568434801f003c287806110a6114c67e860f0d6613d46b4400f801e11ac06280dd81e60432062cd7719c2041c3438575018a003c50484950962037408e82ad1055047600780f3107103760838d770ada19546708575018a003c5048cfd0d6626ec6b4831f01e6209a007c0c50a4e041c67e86af18da35dc3438479092a12c401b82a519c235042b6846b005e08f40c7807102ee037432a8dab1a0606d43c38287020a114c33489b70daa332c1c8825704921d8c6c481390bbe0474128826b0dca003c5cf411d901e20140a38806820b1ee4128880881bb10e406e40c59aee13cc08382a5018a15b4235811d060e041208ec46b0041041e0838061105e018467e86b312aa214a083c57500c233f408387bd0e26094440688531376383441e410780c203cc56f40dd885a1ee2062c0dd0ada144c0e6846b09e6008406281058caa08f43d740c588d613cc010856d085a031206ec56d12ba073423584f301ba00843d640dd89e633f435b8693054a338c2b6895d039a11ac002802f1656) (ReplayFast.packedGroup 6 0x219c43684950a1e15bc38c86330d52195c34d8cbf0032210c03387f503220f9c15780f310b201245d887c304ba321406584b506860e440db81b90216012a033c86710da20d400c88430a1e15bc43084370d5232fc01c884f08aa291442c40398072040a00cc861086e143c2b789968017064428b824f0422190c314808f04dd000600086b10131000604c800b003209a4000859300ce090c07980b301b60724601406780d2019c3be866f00d601bc3c484b518f220ea034c66f00d601bc698870680cf019c037806b0cde01a4698800100c21e52034c00100c21e32033c3350d5e31b43228625003201a4036851500ce026c3a585810a5e03143a0824f03be064439b40c5801600641348521038a06ca04dc64500ce19bc00085150d66002c00c856d0f121dcc12782510e820e5c04d400b818a0394005878501321ac432280d300ce1e3a069c0c501ca002c3c2851500de01a432280d305460d14218879a81a719bc07f864501a60314072800b0f0a1454037806909121ddc154823701f503fe072800b0f0a01ac03783850f3610c421340d3818a039400587850002006407c87a30e8e03fc069878f0b361ac43038d3d01f703cc39a400b818a002c00040e5818a00040058001018a31e407c87470f460064069859b0d62181c69e822b0e69034e000801904d2338c02783fd02021e3a062c0010032031467e86b10c0e1e9400387a31a7a014c39a40c580020f2c00080c50e2a01ac037806d01a6137c3c18cfd0a221ac427e866f0abe31dc3ca40d38002031438a84df1aee1494035806f0cde1e5469884b50f1a2f9c3cf40c580de01b427f40198032026667e800080331bdc241801880cf01bc03485151ae50066358866f000201ac037823d04f21e5425a801918f21e7a005ccfd1a7e3502000c0c50dee000400586f080031bac000825100d601a4036821100ce02640ee85a5024618243208d0880cf00040b1870b00ce064400387108133189c31f8d0880cf0004108825100d201b40ec86270c7e019c64486f48003000439080c50e4e002c391871d00d213ac27287310e2a124c1ab400b80161c2c00380990232034c3ca80c50eb60944290871d0b820b7407d84410efe04443c440d381321c742e08119023a0484069871104a2044416e84410e01034e062806b00de01a43ae80d30a2a34c415680e50ce50486035843304b62a1208ec5210e3a03ec37e40998e3a170408c806b00de01a403680990d3e1a7430586750242001c08e84331a6210a4212844f01a6094423685d502461444240878281a71c742e080c50eaa034c3ab411d818a01bc036875b0f2a09442ea842b087e0fa43bf40998e3a170408e8099024301ac037879b086634c421484250f1e275c3c9409980de01b404c411d8e3a01bc0368675000e047404cc4ff0131047606287610f361e9412884330ade1b0c28a8c790f09046600580010e5e0474339869b02321cd46a080070e610466000800b0e5e047433a80670231047638e85c100021cb4035806f1a6210a4394872b01a71104069411980021c94290800b0e5e0314393871d0db216040e2852f01f606ca04dc06b00de34c4214872902021caa005c001018a002c393872d01361c94033c23f0e39002e00080c500d601bc03382510eb612d4339869b0016100c3b0400b8e3a0314037806d1a8213fc005875c80cf031437b871d00d601bc69e81630c0a182465f8641096a08fc0338270822301bc0348515055a05d4072c657046d02762b783048017138438a40018e3a0314000800a81370964035806f096a33ec39c406784b21d32005c23f013a044c08886f700160084033806f00d201b407980ef070203940a78119170a072437d809a823303bc089814f01ce03cc109809504c2323c0e481f3023a09b2072c58701371bd412c809a813b1bdc005802100ce09241268257039203cc07580ef012a039c0f7809b82fa1bd43a2838d0dd5026627287148017290c0058099013a1ab204cc00b0132026c14f8331053a35240f98249013b04b45d2409b86de1dea04cccbb065d002e09a8ba4800311145d280c513721704005809b0826000404c88970696049c356409b801603cc22281e0801703cc4dc850d001600ec2b1809b0256027401781190a9e039208cc6f704221bc2072c06f00d201b45c48b8d15da2e0c1818501065a2e2a04ec06900da1d4c39f87cb0ed21d94127821117da05d204dc563088a002c01d89b900d601a4036809b026e2dc43568b7515d205bc280828b065a054c5b78b7716e60c0c0d787ca8137158c222800b0b820ed4205835a81331114098848e801726e422285c109d2104c64c8001112e135c28f8c450636049c30f8c5306e21ab4174833280031704209823f088a32644dc83b50002049c24740018132000404e809b00d601a4036813716e21ab45bd8ae9029a14045b6832d00162dda062c0bd0e390106020823f10d50106020806101c9010602080b300c2218c020840310d2010408c850f02721efa020c22b00c201040628abd159604045518669033e2b5a062ccfd0d621acc03080411096040441880c5152a0e5c553831f1ad2067c41d40e58fe203944318c7901f1039608c8cfd02421acc2b680e5137a2a0c12782fe81cb046467e812101ca1ac434381330276050c16880f301f2024c4c641438692)))) (q (q (ReplayFast.packedGroup 6 0x2392037c0bd0102169c128806f0032271402280e914310206490825110f501be2c9806e80f7018403d825109d6120c50d407b80c213ac473406f84a609444d9824112d501b6049889880d736ac432406985ce108428b898680c708a4671404b8a4e0934615804a80b7052c1ad405195ba03e454040498ade145c0d84043810a02246a18b571aca2bdc08980e68067013c0264027800a001c671400187ee0002012c7ef0a262192011cac3049620ea00fc4ed000e13ac2ac401989de001a00bc0190729005627380068003000409f4007805a000e00b823f18f2007c11f8003002e001c2788c79002a1514293851b0376008c05980f301de105c5f9810e804708fc005401f9742012200bc017002b0054001803b0325005e11f80150006001420c841b01e604040bb803b018605440308068802b08fc00a801309e1005600a80f30b1a137c5884015802a137c10c4015808603b41d981a8802701840054003802e000c00984a9004e07240404013800601cc14780230026081400a822f139a087c62f815b0d91005624d80ed0065000e147801f0006008c0708e0e8007007c147839d002a009c054836b004a15ac02882f71bf608fc16c800307a50096012801500e61294373823f09e1014600a84df0da207c41d7852517760522013c015051e0bd41798e110726030200fc28f073a007c05482f505e606ac080802301c6334c1c1401f851e009c05b8265166a007c0e08022804f009c126852700970e040f54027851e0e7403981c10046038c2b58a3d012a12ec10c402380e6010c0154017809600a40118027002e0a5c14c829b00a234a400886ef0b120be405c80a9016e091c02d81cb0dfe13c202dc51b08b5014602582351a51012e028804b01520bd40c082f2809701440258073047e0e745ab805b05ee105c264899e80b70bc41e784f119de001c51e841a80a3012c132804b04660e7402d80511b6e0f92028c05b07b60b7c031848d0b8a014406c819d0aa5018e2b4819b0096098c01d839b07260b7c118800500e608fc27882f116ae018c5258203012a05dc052806982a2019e4b2807b02f5018e03184b90041018e07b83d30106088c587405b809600140398257047e0e7464b82f305ee1b2c0a280a9193a0da4028817907ea029464780f307620d3c0a8810703560492028c005091a17140c6817280970e7402582f305ee02dc26a84c900a1012e1ce804b07ae0f3c11d805b05ea02e42fd404b847e0014031804b05e213c4001800707b20294030815080c7018c054804b80960bd202dc3d707aa13645b5404b993a0f7c26a8b6a809302cc00540399012058c428401d995e365400e82a914e900762428d9515a100660d081c30c91002e00c800b10ce09f42418813003a1fd40058867003231e4430885908a600bc3e181511a121904340874907da2bec2768616803b002c433801918f2218442c83b909da0b2c00288430c2e05441b3400b803231e4430885908a601ac2b7801d00161fd41158c910f8621b4287850b1026130c128827304ae1aa404f87ff049232fc42781090202395c421400b803a006463c806b005e002c28588128017145c2b7800b049e16aa00ec01918f201ac017886b003a204c01c87f50063093c0184039803a204c435857d0ade006463c886110b2114c035852504561f0c128803910da143c19b40399a86071412b81e919910076017886b003231e4430885908a601ac572823d0f861ffc0cb814110da00743fa85ff038a14ec0438166803b094c0184019906a0074421803910ce01243fa804b0032142c3e1886b04a60c8a025c0490fea00e44338835003a210c21d802f1026002c127809c8093012400e8843106a00e443382ad0a2a10ec02d83970095016e024801d108620d401c8867055a145421d8183009721b40348637086a1a543424049800a204c293803910ce20d400e88430876081c02588611742060c3e18c03009221b41288e16809700b433d8858807320d400e8843000e218402987c309da00b4002805b1025007641a802f0e3e03cc3e1843f10b2007412b82470492042401c800710c22ec402587f503a2097428c825300ce12644358db900da155c57084f7032e054411e87fe80db15f435483611a2232fc436852f0191019e4308bb110b2213c2308ae3013d012e08a81c106fd00e600e82570492042412381b510b220d4433804b19b600e46a18861109e21b455c8d0a8097219c07980670f85007642c806f10ce01b42208861011e1b4c66f8a4d109e21ac01c801d0095023e037886700da11044308bb110b220d407987c3087e19bc4b187f50072213c6328d0b01760122037c85901e6001c430806f0db6190c24187c310260544128827080df337c526884f093221aa036c0f30f8620d42b7851500da019e03387f480db03cc3e18cdb0c622184261881280d70374477404596561a443498ce10dae36aa00cc005005e1fd441a84ad032201144368019009611140b885c910860f0434686671316213c65a83a2808b0e940228005106a210c42c84e7071221ac249815680d3139c4354067805e064441a856f087e094c1be8813000a139c018886a8097219c01787f5032220d42b7886d092a006407987c304ba10fc1be8813000a033c1518049033100663fa801904a600843e14019800221840178835086e) (q (ReplayFast.packedGroup 6 0x9ac33b403399fa1ac4330803501fa209a018c231049100b667a8d1703d9007e0cf80b2802b005467e86b10d0e25dc1518ce10022012c0da84fb0f0e14bc18e81e300a9005663c8015004e005c00088410cd2217a00ac01500220a242014015804e00441528015058a005c11580af01ed00560138c79002e168400080270546005c1528cfd0d62198403e8015047a201200ac027054633f43588661000201f400a831d18f2005c3578c6d003e14bc1bc401f804e00444e58369002e31e4152883b058a043467e86bb0a5a140c28385690aca01d46dc814f01be04a411d8255118d005663c8027002e20ec0008cfd0d6219bc63388368023028c00a80f9005a04342d28cfd0d6600442b68001006e007a016c4ad002a00cc01c800100ce33f435c86811af601442008031005900e600a80f90fd900ce00a80f90fda00e4000801500e600cc67e80f9095a05fc229867702ba095c13f87e6807300442fa4033802a33f435880f9002215b40198b4b0fe500ce00a8021021a00a601b80b2802b0044256856d005200cc000803919c62ef467e89430d621acc34382d1002a1dcc5328983167624ba01cc33f005100ce014844508ee00ca01bc017004d00c600b80b2805331e4059401f9a3e1dcc4c44015885e17d2008c7af00e60a9400f80ef01d6005401580291a1e08d401880110012129c1224031854a00a411a80eb003e03bc0398cfd0d6219842d48593006201340738ab7006e0002014c0eb00e603bc00f82a5002a00ac67e86b10cc2009c2d48593049204b40938001005200c407e8037900a093c4db899280632b9c53440298022129c4a88020802b01cc01384ad005200c41238261076e0a2c026801505b6013c0c581a68063071c0148073004e12b41188203009a00845de801507da013c16d801905d605aa00fc027002e03cc036401d876606f200cc193063600b200bc4ef0a4a005c7048242802f006429682911a2e0b0464f8447002e01e417d4017803214b4148808d1a2e111c16083590cb600741de831b002e32a200ec0ed075a1bba00cc019003a0a844c78333015203cc048401d8032149408b40198032147c148803f003a03b403b401d888e06b200cc2c1088e147c1a88359064e072451e4015809e0c6400a8019193e31540594019809e0c541f6816500be164c27684e700322b7407c8c2d0a4e1a8c06b81ec8033171435180d501ae0a142d8848e802b013c1f683151bf2005401e86a30142029c054805d01aa004400c81cf02d602ca00cc04f07da08cc1ee848d015602ca00ac04f0b1e186c05486a2802716640004003800a018c3fe400180060004404400380060012000c01309d60004429400389de004a000c0130062000417e80030ff500060178019016a215c00a8229000209a4106401990aa13940094015802616fc00a842b003a361448180191361007600a842b002616fc000801f1912064431d86871b0a008421580130b7e36142728c7900260074018c4ef0059007e00a801f18f22aec058893a803f005406e8000802b09642b780150fd606c4017401989ca02d44d740158026000428b85150fd60554415401380160054671800b0aea004c00c801f0c5a00ba00fc0130032144c0e684f3001633f435d8643002a00045dd80210a46149450a8979000e17d44a489711a12057c36040198032004c0058cfd0d623384343857500020184429811b01e620ac5c088388033004c279800b19fa1ac434380011776008463c8523130e26b45c080f31329004e00c801300160054000801f14322a5c4d88bbb049e1434292868b0be9007e00080190026002c67e86b1002a15b428d8ba1021a1b743f580f912f219540348007002a002c000851b174203e450a807319fa1aec321808b0562098412b89c08033004c00580010892006400f847701f21faa00fc00b19fa1ac43438001009a26c4010804f0a2e0b4200cc0010dba214a009c00101e6004c11580008027004c0058001003e2b3400c8a530ef5007e00384e7001633f435886870062010453b8295152d00666a18acc802b002c051885300a60002006c0070019000600084ef00290006000800a802b0004005801f10a6006400a8839005e01fc0168005101219c442b80070ff6096402480e90fd50056002802d003e061c01d801502ee1ee401c805b01490056003800d00b62762000c0010806011409e8cfd0d621a1c0038015006e16946ca84e7008100de0228cfd0d6200643bc87ea802b00040228d03039204f467e86b1047a1e9c05980db002a31fc3f54015883e06441944001808a04f467e86bb0c861ac46708687000e0bf411e85750032000468181b5002a348423c8d010f0e00dc19d82b3057a0e7c5e14015936223944a6811f14310006022813d19fa1abc63686b119c2001c17e86bb047a006400a8041191623943cc8a190a4e015c5c78ac703d20d540b180011b722d340378ab280af2f9c63c8a97195e015a00ac045002a04f2037c2570b1e0332022c045000e0014030806313a901162768852803301ec00c87b904a609440378acf142a26b40b4806f00f625242d38acd0f72094450a823d13aa01142858aca80df01bc00c800a80df04f411e810480630714025401989ca006405e88e304a2285a00cc0bd010201ec2d485a700de227c470803111120064449804501d2) (ReplayFast.packedGroup 4 0x667e86bb0c861ac43378011000608f4009802f049a091c084811304ae0004638852f0a0e01dc18e80f11a6226645148804802b01cc0e280431aca000459a86350212044c111853b188614dc28383a701e20c7453d8d31084a114c41d4013816631e40088027002e13b441e8011004e005c2768add0025003e000810d13a2108c5d3833c8007018400780030051003e0018011002a009c67e86b10d5e3384636800f11e636ac04b400f8022003c5498003002a00443c585f4802b0054007c01110ca003c02c8184801f003c008885a8007007c2e28011139e33f400080230006338c4c580f3079225c422789b702ba2a32011c01f088a06140138cfd0d5e31b43588ce11776143400884e700d6010200fc021003e008c67e80010d6600442298d6902ba03cc552831f14c1008e0008cfd13961acc0d1401f802233f435880f3004600440798adc802b0094008c015015a0a940088015047a007c67e86b90d021ac43308687000200cc0188065005a20ec0978d7a806333f435c86810d62198401a80fd1af620ea016c011002a02cc11e801f000200cc016820f19fa1aec32186b10cc21a1c032880504ea095c29385510b6604b4124402d8a4e00b40f680d1025600c405f403399fa1ac433086870d6600542b680330a2a01943b988051076))) (q (ReplayFast.packedGroup 3 0x2e45e181cb1665000e00280070b62097c1f1800305e900560008011139e289407b825f007e031a009c4ef0001004600084ef09ca101c0088587175e0e4c009828f002a1b12009c407017a00442c38baf007603b407a80f30726389c66885b10b5e34a43448013000726440014015816e33a4310401380e20c840154011847e0002007c3db079a0062005c2930039000e2a9837300310006005859300261b74009826719c6004c001833f0006146c00980ef0022000c009802719fa1ac43378015002e00040e4804713a207dc12b8249021203cc007401780060044009802719fa1ac433780150002072403984a70129) (q (ReplayFast.packedGroup 1 0x167c0398005000e0054001804b03820b7404a801b0899000e000859d001a0044275800909ca1884005839b0b3e00ec0018d850032003c58382f50042) (ReplayFast.packedGroup 0 0x4c00085a3000a001c0ac80010b3a003400884eb00121394310800b0736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21220 : (runProg 6 (evenMask 217) (s21220,get4 s21220 0) p21220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h82 h84 h90 h93 h94 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s21220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4826 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1161 71),Z5610,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2259,(R Z7561 u82 82),Z2259,Z2259⟩,Z3445⟩,⟨⟨Z284,(R Z4916 u84 84),Z284,Z284⟩,⟨(R u92 Z1650 92),Z5736,(R u92 Z1650 92),(R u92 Z1650 92)⟩,Z2487,Z3762⟩,⟨⟨Z535,(R Z5064 u84 84),Z535,Z535⟩,⟨Z1820,(R Z6759 u104 104),Z1820,Z1820⟩,Z2755,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5256,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2053 u56 56),(R Z6955 u82 82),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u63 (R u57 Z3031 57) 63),Z4530⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4844 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1223 120),Z5634,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2316 u61 61),Z7697,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3524⟩,⟨⟨(R u71 Z318 71),Z4984,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1706,Z5772,Z1706,Z1706⟩,(R u121 Z2544 121),Z3823⟩,⟨⟨(R Z675 u10 10),(R (R Z5119 u84 84) u109 109),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1893,(R Z6799 u82 82),Z1893,Z1893⟩,(R u126 Z2807 126),(R Z4051 u84 84)⟩,⟨⟨Z958,(R Z5277 u109 109),Z958,Z958⟩,⟨Z2147,(R Z7212 u82 82),Z2147,Z2147⟩,(R u92 Z3116 92),Z4654⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4864 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5666,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u126 Z2386 126),Z7797,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3618⟩,⟨⟨(R u7 Z337 7),Z5007,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1749,Z5812,Z1749,Z1749⟩,Z2613,Z3873⟩,⟨⟨(R u7 Z714 7),(R Z5153 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1945,Z6849,Z1945,Z1945⟩,Z2863,Z4215⟩,⟨⟨(R u93 Z1054 93),Z5305,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2194,(R Z7398 u82 82),Z2194,Z2194⟩,(R u126 Z3302 126),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4887 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1582 93),Z5711,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7845 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3708⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5030 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1773,Z6049,Z1773,Z1773⟩,(R u116 Z2694 116),Z3939⟩,⟨⟨Z762,Z5218,Z762,Z762⟩,⟨(R u7 Z1986 7),(R Z6874 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2947 57),Z4455⟩,⟨⟨Z1102,(R Z5590 u109 109),Z1102,Z1102⟩,⟨Z2236,Z7485,Z2236,Z2236⟩,Z3372,(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2273,(R Z7607 u104 104),Z2273,Z2273⟩,Z3456⟩,⟨⟨Z290,(R Z4929 u109 109),Z290,Z290⟩,⟨(R u1 Z1672 1),(R Z5753 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2502 u104 104),Z3778⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨Z1827,Z6775,Z1827,Z1827⟩,(R Z2770 u125 125),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5261,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z6984,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3048 121),(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4850 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1341,Z5645,Z1341,Z1341⟩,⟨(R Z2321 u61 61),Z7708,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3534⟩,⟨⟨(R u71 Z322 71),Z4991,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1724,Z5781,Z1724,Z1724⟩,(R u121 Z2551 121),Z3833⟩,⟨⟨Z682,(R Z5129 u84 84),Z682,Z682⟩,⟨Z1909,Z6810,Z1909,Z1909⟩,(R u126 Z2815 126),Z4083⟩,⟨⟨(R Z968 u84 84),Z5281,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2161 u10 10),(R Z7267 u104 104),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u62 Z3193 62),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4870 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5673,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),Z7802,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3635⟩,⟨⟨(R u7 Z341 7),(R Z5013 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1753,(R Z5821 u109 109),Z1753,Z1753⟩,(R u116 Z2642 116),Z3877⟩,⟨⟨(R u7 Z723 7),(R (R Z5166 u84 84) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1955,Z6856,Z1955,Z1955⟩,(R u120 (R u116 Z2909 116) 120),Z4248⟩,⟨⟨(R u93 Z1067 93),Z5460,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2207,Z7420,Z2207,Z2207⟩,(R u126 Z3306 126),(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4894 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1606,(R Z5717 u109 109),Z1606,Z1606⟩,(R (R Z2453 u109 109) u127 127),Z3716⟩,⟨⟨(R u65 Z431 65),Z5036,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1793,Z6715,Z1793,Z1793⟩,(R u116 Z2700 116),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z783 u12 12),Z5238,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1996 7),Z6880,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2961 121),Z4475⟩,⟨⟨(R Z1126 u94 94),Z5594,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2240,(R Z7508 u82 82),Z2240,Z2240⟩,Z3378,(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4834 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,Z5621,Z1193,Z1193⟩,⟨Z2282,Z7615,Z2282,Z2282⟩,Z3489⟩,⟨⟨Z294,Z4933,Z294,Z294⟩,⟨(R u65 Z1692 65),(R Z5761 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2507,Z3786⟩,⟨⟨(R u93 Z628 93),(R (R Z5094 u84 84) u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1836,Z6782,Z1836,Z1836⟩,(R u62 Z2780 62),(R (R Z4027 u12 12) u76 76)⟩,⟨⟨Z877,Z5266,Z877,Z877⟩,⟨(R u57 Z2102 57),Z6988,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3069 u127 127),Z4594⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4854 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1372 92),(R Z5655 u109 109),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u62 Z2356 62),Z7727,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3551⟩,⟨⟨(R u71 Z328 71),Z4997,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1732,(R Z5791 u109 109),Z1732,Z1732⟩,(R Z2581 u52 52),Z3859⟩,⟨⟨(R u74 Z689 74),(R (R Z5140 u84 84) u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R Z1922 u109 109),Z6815,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u63 Z2836 63),Z4099⟩,⟨⟨Z982,(R Z5288 u109 109),Z982,Z982⟩,⟨(R u74 Z2169 74),Z7275,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u126 Z3207 126),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u62 Z1516 62),Z5689,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z7812,Z2402,Z2402⟩,Z3651⟩,⟨⟨(R u71 Z362 71),Z5017,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1758,(R Z5828 u109 109),Z1758,Z1758⟩,(R u116 Z2647 116),Z3881⟩,⟨⟨(R u71 Z740 71),(R Z5172 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1971 u104 104),Z6860,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u120 (R u116 Z2922 116) 120),Z4422⟩,⟨⟨Z1079,Z5468,Z1079,Z1079⟩,⟨Z2219,Z7464,Z2219,Z2219⟩,Z3323,(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4906 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5725 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2469,Z3737⟩,⟨⟨(R u74 Z484 74),Z5042,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1808,Z6724,Z1808,Z1808⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z800,Z5242,Z800,Z800⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2971 57) 62),Z4490⟩,⟨⟨(R u7 Z1132 7),(R Z5600 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2244,(R Z7539 u82 82),Z2244,Z2244⟩,Z3386,(R (R Z4779 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4840 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1207 u56 56),(R Z5628 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2293 u76 76),Z7627,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3505⟩,⟨⟨(R u7 Z302 7),Z4980,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u65 Z1700 65),(R Z5766 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2535 121),Z3805⟩,⟨⟨Z652,(R Z5100 u84 84),Z652,Z652⟩,⟨(R u116 Z1860 116),Z6789,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u62 Z2792 62),(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z938,Z5271,Z938,Z938⟩,⟨(R u121 Z2123 121),(R Z7017 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3094 u28 28) u64 64),(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1377 92),Z5661,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u62 Z2364 62),Z7772,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3614⟩,⟨⟨(R u71 Z332 71),Z5003,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1740,Z5797,Z1740,Z1740⟩,(R u116 Z2587 116),Z3863⟩,⟨⟨Z705,(R Z5148 u84 84),Z705,Z705⟩,⟨Z1927,Z6832,Z1927,Z1927⟩,(R u120 Z2852 120),(R Z4154 u84 84)⟩,⟨⟨Z1030,Z5294,Z1030,Z1030⟩,⟨(R u74 Z2177 74),Z7289,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4743 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u63 Z1560 63),Z5703,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2413 63),(R Z7826 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3677⟩,⟨⟨(R u71 Z368 71),Z5023,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1762,Z5839,Z1762,Z1762⟩,Z2655,Z3885⟩,⟨⟨(R u71 Z748 71),(R Z5188 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1975,Z6866,Z1975,Z1975⟩,(R u57 Z2939 57),(R Z4438 u109 109)⟩,⟨⟨Z1097,Z5488,Z1097,Z1097⟩,⟨Z2225,Z7473,Z2225,Z2225⟩,Z3341,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4911 u84 84),Z247,Z247⟩,⟨(R u92 Z1637 92),(R Z5730 u109 109),(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R Z2479 u64 64),Z3757⟩,⟨⟨(R Z514 u12 12),(R Z5058 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1816,Z6749,Z1816,Z1816⟩,(R Z2740 u61 61),(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z5250 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2035,Z6926,Z2035,Z2035⟩,(R u57 Z3021 57),Z4506⟩,⟨⟨(R u7 Z1146 7),Z5604,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R Z7548 u82 82),Z2250,Z2250⟩,Z3425,(R (R Z4802 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4827 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1163 71),Z5611,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2269,Z7581,Z2269,Z2269⟩,Z3446⟩,⟨⟨Z285,Z4925,Z285,Z285⟩,⟨(R Z1656 u94 94),Z5738,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2493,Z3763⟩,⟨⟨(R Z540 u76 76),(R (R Z5065 u84 84) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1822,Z6760,Z1822,Z1822⟩,(R Z2766 u125 125),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u1 Z825 1),Z5258,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z2054 u56 56),Z6971,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3032 57),Z4531⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4845 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1224 120),Z5636,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2318 u61 61),Z7701,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3525⟩,⟨⟨(R u71 Z319 71),Z4985,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,(R u121 Z2547 121),Z3824⟩,⟨⟨Z676,(R Z5120 u84 84),Z676,Z676⟩,⟨Z1898,(R (R Z6801 u82 82) u104 104),Z1898,Z1898⟩,(R u126 (R u120 Z2809 120) 126),Z4055⟩,⟨⟨(R Z964 u84 84),Z5278,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2157,Z7241,Z2157,Z2157⟩,(R u116 (R u92 Z3117 92) 116),Z4659⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4866 u12 12) u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z5668,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R u126 Z2388 126),(R Z7798 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3619⟩,⟨⟨(R u7 Z338 7),Z5008,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1750,(R Z5817 u109 109),Z1750,Z1750⟩,Z2632,Z3874⟩,⟨⟨(R u7 Z716 7),(R Z5155 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1948,(R Z6851 u104 104),Z1948,Z1948⟩,(R Z2877 u127 127),(R Z4221 u109 109)⟩,⟨⟨Z1056,Z5308,Z1056,Z1056⟩,⟨Z2196,(R Z7400 u82 82),Z2196,Z2196⟩,(R u126 Z3303 126),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4889 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1590 93),Z5712,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7850,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3710⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5031 u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1787,Z6089,Z1787,Z1787⟩,(R u116 Z2695 116),Z3947⟩,⟨⟨Z774,Z5235,Z774,Z774⟩,⟨(R u7 Z1987 7),(R Z6875 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u57 Z2948 57) u61 61),Z4470⟩,⟨⟨Z1105,Z5591,Z1105,Z1105⟩,⟨Z2237,(R Z7494 u82 82),Z2237,Z2237⟩,Z3373,(R (R Z4772 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4831 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1172 71),(R Z5617 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2274,Z7608,Z2274,Z2274⟩,Z3458⟩,⟨⟨Z291,Z4930,Z291,Z291⟩,⟨(R u1 Z1674 1),Z5754,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2504 u104 104),Z3780⟩,⟨⟨Z603,(R Z5090 u84 84),Z603,Z603⟩,⟨Z1829,Z6776,Z1829,Z1829⟩,(R Z2771 u125 125),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5262,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2091 57),Z6985,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3058 121),Z4566⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1355,Z5648,Z1355,Z1355⟩,⟨Z2348,(R Z7713 u104 104),Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u71 Z325 71),Z4992,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1726,Z5784,Z1726,Z1726⟩,Z2556,Z3835⟩,⟨⟨(R u74 Z683 74),(R Z5132 u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1919 u109 109),Z6811,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 Z2816 126),Z4087⟩,⟨⟨Z971,(R Z5285 u109 109),Z971,Z971⟩,⟨(R Z2162 u10 10),Z7268,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4871 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5676,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R Z7808 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642⟩,⟨⟨(R u7 Z343 7),Z5014,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1755,(R Z5823 u109 109),Z1755,Z1755⟩,(R u116 Z2643 116),Z3878⟩,⟨⟨(R u71 Z733 71),(R (R Z5167 u84 84) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1956,Z6857,Z1956,Z1956⟩,(R u120 (R u116 Z2911 116) 120),Z4331⟩,⟨⟨Z1072,Z5464,Z1072,Z1072⟩,⟨Z2210,Z7440,Z2210,Z2210⟩,Z3318,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4896 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1609,Z5719,Z1609,Z1609⟩,Z2454,Z3718⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5037,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1796,(R Z6717 u82 82),Z1796,Z1796⟩,(R u120 (R u116 Z2703 116) 120),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨Z788,(R Z5239 u109 109),Z788,Z788⟩,⟨(R u71 Z2016 71),Z6882,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4478⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z5596,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2241,(R Z7515 u82 82),Z2241,Z2241⟩,Z3382,(R (R (R Z4776 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4836 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1194,(R Z5625 u109 109),Z1194,Z1194⟩,⟨Z2285,Z7617,Z2285,Z2285⟩,Z3498⟩,⟨⟨Z295,(R Z4958 u109 109),Z295,Z295⟩,⟨(R u65 Z1694 65),(R Z5762 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2509 57),Z3789⟩,⟨⟨(R u93 Z631 93),(R Z5095 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u116 Z1847 116),Z6785,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u62 Z2781 62),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R Z885 u26 26),Z5268,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 Z2112 121),Z7009,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071,Z4607⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4855 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1373 92),Z5656,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 Z2358 62),Z7729,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3601⟩,⟨⟨(R u71 Z329 71),Z4998,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1734,(R Z5792 u109 109),Z1734,Z1734⟩,(R Z2582 u52 52),Z3860⟩,⟨⟨(R u74 Z691 74),(R Z5141 u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R Z1923 u109 109),Z6821,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u63 Z2842 63),Z4100⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5290 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u74 Z2171 74),Z7277,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u62 Z1520 62),Z5691,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),Z7822,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3665⟩,⟨⟨(R u71 Z363 71),Z5019,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1759,(R Z5830 u109 109),Z1759,Z1759⟩,(R u116 Z2648 116),Z3882⟩,⟨⟨(R u71 Z742 71),(R Z5174 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1972 u104 104),Z6862,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u120 (R Z2928 u104 104) 120),Z4423⟩,⟨⟨Z1081,Z5469,Z1081,Z1081⟩,⟨Z2221,(R Z7469 u104 104),Z2221,Z2221⟩,Z3326,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4908 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1630 u64 64),(R Z5726 u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2472,Z3738⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z5043,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1813,(R Z6726 u104 104),Z1813,Z1813⟩,Z2719,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z5243,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2022 71),Z6921,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3018,Z4494⟩,⟨⟨(R u7 Z1135 7),Z5601,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R (R Z7541 u82 82) u104 104),Z2245,Z2245⟩,Z3388,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 Z1212 120),(R Z5630 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2294 u76 76),Z7629,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3506⟩,⟨⟨(R u7 Z308 7),Z4981,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1701 65),Z5768,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2538 121),Z3806⟩,⟨⟨Z654,(R Z5115 u84 84),Z654,Z654⟩,⟨(R Z1866 u104 104),Z6790,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z940,Z5272,Z940,Z940⟩,⟨(R u121 Z2125 121),Z7018,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4635 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4861 u12 12) u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1393 u89 89),Z5663,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2365 62),Z7775,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3615⟩,⟨⟨(R u71 Z333 71),(R Z5004 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1743,Z5798,Z1743,Z1743⟩,(R u116 Z2589 116),Z3864⟩,⟨⟨(R u7 Z707 7),(R (R Z5149 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1929,(R Z6834 u104 104),Z1929,Z1929⟩,(R u120 Z2854 120),(R Z4162 u84 84)⟩,⟨⟨Z1046,Z5296,Z1046,Z1046⟩,⟨(R u74 Z2180 74),Z7370,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4883 u12 12) u76 76),Z164,Z164⟩,⟨(R u63 Z1562 63),Z5708,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2423,Z7827,Z2423,Z2423⟩,Z3689⟩,⟨⟨(R Z386 u104 104),Z5024,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1763,Z5845,Z1763,Z1763⟩,Z2656,Z3886⟩,⟨⟨(R u71 Z749 71),Z5211,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1976 u104 104),Z6868,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z2940 57),(R Z4439 u109 109)⟩,⟨⟨Z1098,Z5489,Z1098,Z1098⟩,⟨Z2226,(R Z7479 u104 104),Z2226,Z2226⟩,Z3351,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4913 u84 84) u109 109),Z267,Z267⟩,⟨(R u92 Z1638 92),Z5732,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R Z2480 u64 64),Z3758⟩,⟨⟨(R Z515 u12 12),(R Z5061 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1817,Z6753,Z1817,Z1817⟩,(R Z2741 u61 61),(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z5251,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2041,Z6928,Z2041,Z2041⟩,(R u57 Z3022 57),Z4514⟩,⟨⟨(R u7 Z1148 7),Z5606,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,(R Z7549 u82 82),Z2253,Z2253⟩,Z3427,(R (R (R Z4805 u12 12) u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4828 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1167 71),Z5612,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2270,Z7584,Z2270,Z2270⟩,Z3451⟩,⟨⟨Z287,Z4926,Z287,Z287⟩,⟨(R u1 Z1663 1),Z5739,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2499,Z3775⟩,⟨⟨(R Z541 u76 76),(R Z5066 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1823,Z6761,Z1823,Z1823⟩,(R Z2767 u125 125),(R (R (R Z4018 u12 12) u76 76) u109 109)⟩,⟨⟨(R u1 Z827 1),Z5259,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2083,Z6976,Z2083,Z2083⟩,(R u57 Z3033 57),Z4539⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4847 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1228 120),Z5639,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2319 u61 61),Z7705,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3528⟩,⟨⟨(R u71 Z320 71),Z4986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1718,Z5775,Z1718,Z1718⟩,(R u121 Z2548 121),Z3825⟩,⟨⟨(R Z678 u10 10),(R Z5127 u84 84),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1900,(R Z6802 u82 82),Z1900,Z1900⟩,(R u126 (R u120 Z2812 120) 126),Z4063⟩,⟨⟨(R Z966 u84 84),Z5279,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2159 u10 10),Z7244,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u62 Z3191 62),Z4679⟩⟩,⟨⟨⟨Z88,(R (R (R Z4868 u12 12) u76 76) u109 109),Z88,Z88⟩,⟨(R u93 Z1487 93),Z5670,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2390 126),Z7799,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3620⟩,⟨⟨(R u7 Z339 7),Z5010,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1751,(R Z5818 u109 109),Z1751,Z1751⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨(R u7 Z719 7),(R Z5163 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1949,Z6852,Z1949,Z1949⟩,(R u120 (R u116 Z2905 116) 120),(R Z4222 u109 109)⟩,⟨⟨(R u93 Z1058 93),(R Z5435 u109 109),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2198,Z7412,Z2198,Z2198⟩,(R u126 (R u120 Z3304 120) 126),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4890 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1591 93),Z5713,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2451 u109 109) u127 127),Z3712⟩,⟨⟨(R u65 Z424 65),(R Z5032 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1788,Z6529,Z1788,Z1788⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z5236,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u7 Z1993 7),(R Z6877 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121),Z4471⟩,⟨⟨(R (R Z1123 u82 82) u94 94),Z5592,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2238,(R Z7497 u82 82),Z2238,Z2238⟩,Z3375,(R (R Z4773 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4832 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),Z5619,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2279,(R Z7613 u104 104),Z2279,Z2279⟩,Z3471⟩,⟨⟨Z292,Z4931,Z292,Z292⟩,⟨(R u1 Z1675 1),Z5755,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2505 u104 104),Z3782⟩,⟨⟨(R Z620 u29 29),(R Z5091 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1831,(R Z6779 u82 82),Z1831,Z1831⟩,Z2772,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5263,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u57 Z2093 57),Z6986,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3059 121),Z4567⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4852 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨(R u62 Z2351 62),Z7714,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3546⟩,⟨⟨(R u71 Z326 71),(R Z4994 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1729,(R Z5789 u109 109),Z1729,Z1729⟩,Z2560,Z3854⟩,⟨⟨(R u74 Z685 74),(R Z5136 u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1920,(R Z6813 u104 104),Z1920,Z1920⟩,(R u126 Z2818 126),(R Z4091 u109 109)⟩,⟨⟨Z973,(R Z5286 u109 109),Z973,Z973⟩,⟨(R u74 Z2166 74),(R Z7273 u104 104),(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u126 Z3201 126),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4872 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5680 u109 109),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2396 u109 109),(R Z7809 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3645⟩,⟨⟨(R u7 Z344 7),Z5015,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1756,(R Z5824 u109 109),Z1756,Z1756⟩,(R u116 Z2644 116),Z3879⟩,⟨⟨(R u71 Z736 71),(R (R Z5168 u84 84) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1957,(R Z6858 u104 104),Z1957,Z1957⟩,(R u120 Z2913 120),(R Z4339 u109 109)⟩,⟨⟨Z1076,(R Z5465 u109 109),Z1076,Z1076⟩,⟨Z2216,Z7461,Z2216,Z2216⟩,Z3319,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4899 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1614,Z5720,Z1614,Z1614⟩,Z2461,Z3733⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5038,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1799,Z6720,Z1799,Z1799⟩,(R u120 (R u116 Z2704 116) 120),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z794,Z5240,Z794,Z794⟩,⟨(R u71 Z2018 71),Z6901,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4482 u109 109)⟩,⟨⟨(R (R Z1128 u82 82) u94 94),Z5598,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2242,(R Z7516 u82 82),Z2242,Z2242⟩,Z3384,(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4838 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1203,(R Z5626 u109 109),Z1203,Z1203⟩,⟨(R Z2290 u76 76),(R Z7623 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3500⟩,⟨⟨Z296,Z4960,Z296,Z296⟩,⟨(R u65 Z1695 65),(R Z5763 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2512 57),Z3801⟩,⟨⟨(R u93 Z637 93),(R Z5096 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u116 Z1854 116),Z6786,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u62 Z2789 62),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z924,(R Z5269 u109 109),Z924,Z924⟩,⟨(R u121 Z2117 121),(R Z7011 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3092 u52 52) u64 64),(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4857 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1374 92),Z5657,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u62 Z2360 62),Z7769,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3609⟩,⟨⟨(R u71 Z330 71),Z5000,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1735,(R Z5794 u109 109),Z1735,Z1735⟩,Z2585,Z3861⟩,⟨⟨(R u74 Z696 74),(R Z5142 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1924,Z6826,Z1924,Z1924⟩,(R u63 Z2843 63),Z4107⟩,⟨⟨Z1023,Z5292,Z1023,Z1023⟩,⟨Z2173,(R Z7283 u104 104),Z2173,Z2173⟩,(R u63 Z3231 63),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5694,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u63 Z2407 63),(R Z7823 u104 104),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3672⟩,⟨⟨(R u71 Z365 71),(R Z5021 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1760,(R Z5833 u109 109),Z1760,Z1760⟩,(R u116 Z2649 116),Z3883⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1973 u104 104),(R Z6864 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2935 57),Z4431⟩,⟨⟨Z1082,(R Z5482 u109 109),Z1082,Z1082⟩,⟨Z2223,Z7470,Z2223,Z2223⟩,Z3333,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5727 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R Z2475 u64 64),Z3739⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5047,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1814,Z6727,Z1814,Z1814⟩,Z2722,(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z5247,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2023 71),Z6924,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 (R u57 Z3019 57) 63),Z4498⟩,⟨⟨(R u7 Z1139 7),Z5602,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,(R Z7542 u82 82),Z2247,Z2247⟩,Z3390,(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4842 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u120 Z1217 120),Z5632,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2297,Z7639,Z2297,Z2297⟩,Z3512⟩,⟨⟨(R u7 Z310 7),Z4982,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3808⟩,⟨⟨Z655,(R Z5116 u84 84),Z655,Z655⟩,⟨Z1871,(R Z6793 u82 82),Z1871,Z1871⟩,(R u126 Z2803 126),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z942,Z5273,Z942,Z942⟩,⟨(R Z2131 u109 109),Z7031,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u116 (R u92 Z3106 92) 116),(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4862 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5664 u109 109),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u62 Z2367 62),(R Z7787 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3616⟩,⟨⟨(R u7 Z335 7),Z5005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1744,Z5802,Z1744,Z1744⟩,(R u116 Z2598 116),Z3866⟩,⟨⟨(R u7 Z710 7),(R Z5150 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,Z6835,Z1937,Z1937⟩,(R u120 Z2855 120),(R Z4182 u84 84)⟩,⟨⟨(R Z1049 u29 29),Z5298,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2183 u122 122),(R Z7372 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,(R (R Z4884 u12 12) u76 76),Z180,Z180⟩,⟨(R Z1574 u29 29),(R Z5709 u109 109),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2432,Z7829,Z2432,Z2432⟩,Z3696⟩,⟨⟨(R u1 Z398 1),Z5025,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1764,Z5848,Z1764,Z1764⟩,Z2665,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),Z5212,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1981 7),Z6870,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2941 57),Z4447⟩,⟨⟨Z1100,Z5587,Z1100,Z1100⟩,⟨Z2228,(R Z7480 u104 104),Z2228,Z2228⟩,Z3353,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z268,(R Z4914 u84 84),Z268,Z268⟩,⟨Z1640,Z5733,Z1640,Z1640⟩,Z2481,Z3759⟩,⟨⟨(R Z518 u12 12),(R Z5062 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1818,Z6756,Z1818,Z1818⟩,(R Z2744 u61 61),(R (R Z4007 u12 12) u76 76)⟩,⟨⟨Z811,Z5252,Z811,Z811⟩,⟨Z2045,(R Z6948 u82 82),Z2045,Z2045⟩,(R u63 (R u57 Z3029 57) 63),Z4515⟩,⟨⟨(R u7 Z1149 7),Z5608,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R (R Z7557 u82 82) u104 104),Z2254,Z2254⟩,Z3428,(R (R Z4807 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4829 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1169 71),Z5613,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2271,Z7605,Z2271,Z2271⟩,Z3452⟩,⟨⟨Z289,Z4927,Z289,Z289⟩,⟨(R u1 Z1666 1),Z5748,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2501 u104 104),Z3776⟩,⟨⟨(R Z543 u76 76),(R Z5067 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1825,Z6764,Z1825,Z1825⟩,(R Z2769 u125 125),(R (R (R Z4019 u12 12) u76 76) u109 109)⟩,⟨⟨(R u65 Z849 65),(R Z5260 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),Z6978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3047 121),Z4554⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4849 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1229 u84 84),Z5643,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2320 u61 61),(R Z7707 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3531⟩,⟨⟨(R u71 Z321 71),Z4987,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1723,Z5779,Z1723,Z1723⟩,(R u121 Z2550 121),Z3830⟩,⟨⟨(R u74 Z679 74),(R Z5128 u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1903,(R Z6805 u82 82),Z1903,Z1903⟩,(R u126 (R u120 Z2813 120) 126),Z4071⟩,⟨⟨(R Z967 u84 84),Z5280,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2160 u10 10),Z7265,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u62 Z3192 62),Z4714⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4869 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5672 u109 109),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z7800,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3632⟩,⟨⟨(R u7 Z340 7),Z5012,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1752,(R Z5819 u109 109),Z1752,Z1752⟩,(R u116 Z2640 116),Z3876⟩,⟨⟨(R u7 Z722 7),(R (R Z5165 u84 84) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1950,Z6853,Z1950,Z1950⟩,(R u120 Z2908 120),Z4239⟩,⟨⟨(R u93 Z1060 93),(R Z5456 u109 109),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2204,Z7419,Z2204,Z2204⟩,(R u126 (R u120 Z3305 120) 126),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R Z4892 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1604 u127 127),Z5715,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2452 u127 127),Z3713⟩,⟨⟨(R u65 Z428 65),(R Z5034 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1791,(R Z6609 u104 104),Z1791,Z1791⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z5237,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u7 Z1995 7),Z6878,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121),Z4474⟩,⟨⟨(R (R Z1124 u82 82) u94 94),Z5593,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2239,(R Z7506 u82 82),Z2239,Z2239⟩,Z3376,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4833 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,Z5620,Z1182,Z1182⟩,⟨Z2280,Z7614,Z2280,Z2280⟩,Z3472⟩,⟨⟨Z293,Z4932,Z293,Z293⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2506 u104 104),Z3783⟩,⟨⟨Z621,(R Z5092 u84 84),Z621,Z621⟩,⟨Z1833,Z6780,Z1833,Z1833⟩,(R u62 Z2777 62),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z868,Z5264,Z868,Z868⟩,⟨(R u57 Z2095 57),(R Z6987 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121),Z4575⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4853 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1361,Z5654,Z1361,Z1361⟩,⟨(R u62 Z2354 62),(R Z7723 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3547⟩,⟨⟨(R u71 Z327 71),Z4995,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1731,(R Z5790 u109 109),Z1731,Z1731⟩,Z2579,Z3858⟩,⟨⟨Z687,(R Z5138 u84 84),Z687,Z687⟩,⟨(R Z1921 u109 109),Z6814,(R Z1921 u109 109),(R Z1921 u109 109)⟩,Z2825,Z4095⟩,⟨⟨Z976,(R Z5287 u109 109),Z976,Z976⟩,⟨Z2167,Z7274,Z2167,Z2167⟩,(R u126 Z3202 126),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4874 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u62 Z1515 62),(R Z5685 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,(R Z7811 u104 104),Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u71 Z361 71),Z5016,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1757,(R Z5826 u109 109),Z1757,Z1757⟩,(R u116 Z2645 116),Z3880⟩,⟨⟨(R u71 Z739 71),(R (R Z5170 u84 84) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1968,Z6859,Z1968,Z1968⟩,(R u120 (R u116 Z2917 116) 120),Z4350⟩,⟨⟨Z1077,Z5466,Z1077,Z1077⟩,⟨Z2217,(R Z7463 u104 104),Z2217,Z2217⟩,Z3321,(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5723,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2463,Z3735⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5040,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1805,Z6723,Z1805,Z1805⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z799,Z5241,Z799,Z799⟩,⟨(R u71 Z2019 71),Z6919,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 (R u57 Z2970 57) 62),Z4486⟩,⟨⟨Z1129,Z5599,Z1129,Z1129⟩,⟨Z2243,(R Z7518 u82 82),Z2243,Z2243⟩,Z3385,(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4839 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1205 u56 56),(R Z5627 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2292 u76 76),(R Z7624 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3501⟩,⟨⟨Z298,Z4979,Z298,Z298⟩,⟨(R u65 Z1698 65),(R Z5764 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2518 57),Z3803⟩,⟨⟨(R Z647 u109 109),(R Z5098 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u116 Z1858 116),(R Z6788 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u62 Z2790 62),(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z926,Z5270,Z926,Z926⟩,⟨(R u121 Z2119 121),Z7012,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4859 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1376 92),Z5659,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u62 Z2362 62),(R Z7771 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3613⟩,⟨⟨(R u71 Z331 71),Z5002,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1739,Z5796,Z1739,Z1739⟩,(R Z2586 u52 52),Z3862⟩,⟨⟨(R Z702 u94 94),(R Z5146 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1925,Z6831,Z1925,Z1925⟩,(R Z2848 u56 56),(R Z4151 u84 84)⟩,⟨⟨Z1027,Z5293,Z1027,Z1027⟩,⟨(R u74 Z2175 74),(R Z7284 u104 104),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4879 u12 12) u76 76) u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1553,Z5700,Z1553,Z1553⟩,⟨(R u63 Z2409 63),(R Z7824 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3675⟩,⟨⟨(R u71 Z366 71),Z5022,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1761,Z5838,Z1761,Z1761⟩,Z2651,Z3884⟩,⟨⟨(R u71 Z746 71),(R Z5185 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1974 u104 104),Z6865,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2936 57),Z4435⟩,⟨⟨Z1088,(R Z5484 u109 109),Z1088,Z1088⟩,⟨Z2224,Z7471,Z2224,Z2224⟩,Z3337,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4910 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5728 u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2477 u64 64),Z3756⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5052,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1815,Z6748,Z1815,Z1815⟩,Z2735,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z5248,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z2032,Z6925,Z2032,Z2032⟩,(R u57 Z3020 57),Z4499⟩,⟨⟨(R u7 Z1141 7),Z5603,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R (R Z7547 u82 82) u104 104),Z2248,Z2248⟩,Z3422,(R (R Z4801 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4843 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1222,Z5633,Z1222,Z1222⟩,⟨Z2310,Z7660,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u7 Z317 7),(R Z4983 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1704 65),Z5770,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3809⟩,⟨⟨Z667,(R Z5117 u84 84),Z667,Z667⟩,⟨Z1879,(R Z6798 u82 82),Z1879,Z1879⟩,(R u126 Z2806 126),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z943,Z5275,Z943,Z943⟩,⟨Z2136,Z7199,Z2136,Z2136⟩,(R u116 (R u92 Z3115 92) 116),Z4651⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4863 u12 12) u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5665,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u62 Z2368 62),Z7793,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3617⟩,⟨⟨(R u7 Z336 7),Z5006,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1746,Z5809,Z1746,Z1746⟩,(R (R Z2611 u82 82) u122 122),Z3868⟩,⟨⟨(R u7 Z713 7),(R Z5151 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1942,Z6848,Z1942,Z1942⟩,(R u120 Z2857 120),Z4207⟩,⟨⟨(R u93 Z1051 93),Z5299,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2189,Z7382,Z2189,Z2189⟩,(R u126 (R u120 Z3301 120) 126),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4885 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1581 93),Z5710,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2434,(R Z7843 u104 104),Z2434,Z2434⟩,Z3707⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5029 u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1770,Z5864,Z1770,Z1770⟩,(R u120 (R u116 Z2693 116) 120),Z3915⟩,⟨⟨Z758,Z5216,Z758,Z758⟩,⟨(R u7 Z1984 7),Z6871,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57),Z4452⟩,⟨⟨Z1101,Z5588,Z1101,Z1101⟩,⟨Z2230,Z7483,Z2230,Z2230⟩,Z3357,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4915 u84 84),Z269,Z269⟩,⟨(R u92 Z1649 92),Z5734,(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2486,Z3760⟩,⟨⟨Z519,(R Z5063 u84 84),Z519,Z519⟩,⟨Z1819,Z6757,Z1819,Z1819⟩,(R Z2745 u61 61),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5254,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2048,(R Z6953 u82 82),Z2048,Z2048⟩,(R u63 (R u57 Z3030 57) 63),(R Z4523 u109 109)⟩,⟨⟨(R u71 Z1158 71),(R Z5609 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R (R Z7558 u82 82) u104 104),Z2256,Z2256⟩,Z3430,(R (R Z4811 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21220 ok21220)
