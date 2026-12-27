import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 5903651740395191353366) (lf 57349)) (node (lf 11476967587) (lf 1053958870366240852) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276964839556) (lf 8855446056262632734764) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911075) (lf 999883787524096026) (lf 16040911075) (lf 16040911075))) (node (node (lf 40134926082057) (lf 3375461) (lf 738675005445144602) (lf 40134926082057)) (node (lf 33538124898341) (lf 1116987273641295896) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898083468) (lf 864793387868880954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929871) (lf 7453178234893030866952) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 102258473893899) (lf 7305658340891777351716) (lf 5436219409)) (node (lf 1080961229026328720) (lf 1117024657037197336) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832803989) (lf 8486511185782886891584) (lf 14832803989) (lf 14832803989)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 120409073901723) (lf 1008906381149601846) (lf 891809487940730928) (lf 120409073901723)) (node (lf 12550815898) (lf 1053958868151468072) (lf 12550815898) (lf 12550815898)) (node (lf 15101321435) (lf 1117012568046501978) (lf 15101321435) (lf 15101321435)) (node (lf 3326221) (lf 7453160227091591118868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335429) (lf 3178821) (lf 7674566193072293806102) (lf 1335429)) (node (lf 15369281699) (lf 1053962168901124186) (lf 15369281699) (lf 15369281699)) (node (lf 113263053914246) (lf 8043645207327418089526) (lf 113263053914246) (lf 113263053914246)) (node (lf 16712081637) (lf 114361558278224) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155211) (lf 3539307) (lf 7305793443383040573466) (lf 1155211)) (node (lf 130304007577741) (lf 981886979388424216) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1116994970222919738) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 6272640657369000624136) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422740499) (lf 131950455947288) (lf 7305793448880598712356) (lf 3422740499)) (node (lf 12550824083) (lf 112162400288808) (lf 12550824083) (lf 12550824083)) (node (lf 1835220) (lf 126457528238152) (lf 1835220) (lf 1835220)) (node (lf 206716307161204) (lf 7674521151578461880332) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6241394701) (lf 1026922978950807610) (lf 999907981276201030) (lf 6241394701)) (node (lf 96111964126363120197550110) (lf 1117024657037197352) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 8486511196778003169364) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490073) (lf 6493974571253223391252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 828759098526138390) (lf 4630585349)) (node (lf 127005338427555) (lf 1080990361923141643) (lf 127005338427555) (lf 127005338427555)) (node (lf 12175328513094792527882) (lf 1116992771199664182) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288167125515646877738) (lf 8190984947447971807240) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 253969) (lf 3506547) (lf 7305658338692754096160) (lf 253969)) (node (lf 7449468967) (lf 13690798104) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 8634085135074296856634) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 7305703361494888349704) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 119856096297000) (lf 936849888703545382) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 1053944574500093992) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733373595) (lf 136347495612488) (lf 121510733373595) (lf 121510733373595)) (node (lf 1941725) (lf 7453205258689818394636) (lf 1941725) (lf 1941725))) (node (node (lf 10805829787) (lf 13691347016) (lf 8191291225207982391364) (lf 10805829787)) (node (lf 106115221553312) (lf 8264979109117012951084) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 9150593986731289870426) (lf 15369789635) (lf 15369789635)) (node (lf 3195173) (lf 7231871355800711905300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3424599) (lf 8191246163922941165590) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 119852807553048) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1116992771199778870) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742765) (lf 5903633718300100444168) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433735) (lf 3473789) (lf 999900283084193824) (lf 1433735)) (node (lf 62126769446957) (lf 1008922871206674456) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 1080969471201968192) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 8191237149027105013768) (lf 974947) (lf 974947))) (node (node (lf 100066162565254) (lf 954857688331354156) (lf 891813892698193962) (lf 100066162565254)) (node (lf 1107986125593821334) (lf 119852807815208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 1080990361923141704) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 136348770959432) (lf 123708011454623) (lf 123708011454623)) (node (lf 1613893) (lf 1008900880974020652) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 891787501265010696) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 891794094777942036) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548869) (lf 3211583) (lf 6493947550754970746902) (lf 548869)) (node (lf 12013854883) (lf 119856096297046) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 9150638997438796218412) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911047) (lf 101165808181280) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 3506533) (lf 7453232287984164061210) (lf 79791760605869319544422404)) (node (lf 90673421238059478307651620) (lf 954863182198259736) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6376005711) (lf 8633941019886220738618) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 7231844327605877866504) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14026940557) (lf 116557561364504) (lf 7231889378995314442276) (lf 14026940557)) (node (lf 1466419) (lf 94562832187432) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 8634103152771341254720) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 981886983952621706) (lf 1053942377423388726) (lf 7453376415266868084784) (lf 981886983952621706)) (node (lf 4362575931) (lf 125351037157416) (lf 4362575931) (lf 4362575931)) (node (lf 14967070879) (lf 1117018065604640868) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3162439) (lf 828752501456273430) (lf 1597575)) (node (lf 1026915284114751620) (lf 1035951066443415563) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 8633941017687197483062) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644882660) (lf 999906877670932548) (lf 16644882660) (lf 16644882660))) (node (node (lf 1155085) (lf 3309935) (lf 7674755346455666966554) (lf 1155085)) (node (lf 1062946280693907596) (lf 1053944574500093976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 1117004870257147962) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 100059182333963) (lf 7674755351953225105444) (lf 12013707411)) (node (lf 12416491669) (lf 1026920777309929512) (lf 12416491669) (lf 12416491669)) (node (lf 16644833492) (lf 981901273039798344) (lf 16644833492) (lf 16644833492)) (node (lf 2040055) (lf 6493947545257412608012) (lf 2040055) (lf 2040055))) (node (node (lf 10478164998020239884300) (lf 1053944576715079738) (lf 1071971072872398928) (lf 10478164998020239884300)) (node (lf 1581121) (lf 7822239236948668891180) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 9150611997831264501844) (lf 15101206689) (lf 15101206689)) (node (lf 3277083) (lf 7305631310497920057364) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 882806692101259286) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1080992562758418538) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206375243971) (lf 1053954475205410870) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411962059) (lf 6051198663690790535176) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 3408249) (lf 7305676353091263610912) (lf 647199)) (node (lf 16040468655) (lf 123151745351704) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 9150620990736868098106) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 101164197068808) (lf 16175194321) (lf 16175194321))) (node (node (lf 30238247673875) (lf 126453166161960) (lf 909818389160509478) (lf 30238247673875)) (node (lf 101717107957927) (lf 112163071459368) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 1053962166686400584) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2015470) (lf 828752500785184780) (lf 2015470) (lf 2015470))) (node (node (lf 14966579355) (lf 119852807815179) (lf 8191291226307494019142) (lf 14966579355)) (node (lf 6644342851) (lf 9150422824656682041388) (lf 6644342851) (lf 6644342851)) (node (lf 15504007331) (lf 9150666044325327929434) (lf 15504007331) (lf 15504007331)) (node (lf 3227943) (lf 8191102047635353419796) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3440987) (lf 6125039693076896153626) (lf 581639)) (node (lf 102815948431523) (lf 128649974317080) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 8412724203990356328502) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177963) (lf 828744803935240200) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695919) (lf 9059893259) (lf 7305793446681575456800) (lf 1695919)) (node (lf 62125695639569) (lf 128649974693912) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698569923) (lf 1053954475876499520) (lf 14698569923) (lf 14698569923)) (node (lf 1007667) (lf 8191246156226359771144) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768329) (lf 1053936880133685292) (lf 7305793452179133595690) (lf 18143619768329)) (node (lf 16711688377) (lf 128649974579240) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 1117024657037197384) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 891789696731430924) (lf 3547567) (lf 3547567))) (node (node (lf 123158188531870) (lf 119860458774618) (lf 123158188531870) (lf 123158188531870)) (node (lf 11953940565910847266820) (lf 1080958476085690412) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1062975421309026468) (lf 666609718919331852) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178801) (lf 7453367392674450538516) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7453178242589612261398) (lf 548875)) (node (lf 8338730055520019054755) (lf 126450683002891) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834057990211) (lf 7822257256844736544822) (lf 47834057990211) (lf 47834057990211)) (node (lf 15503777959) (lf 101166210834470) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174032212100) (lf 3424615) (lf 7453250302382673575962) (lf 79174032212100)) (node (lf 97318390292645) (lf 1053942375476805656) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 954865381221662778) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 8191075019440519381000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 119856096296984) (lf 7231916400593078714404) (lf 11879587985)) (node (lf 1499315) (lf 1008900880973791272) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 8855491103254022799424) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 8781316788803793485836) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813709) (lf 1116992772206690358) (lf 114361557975102) (lf 2214813709)) (node (lf 532541) (lf 1117012562409111592) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 1117024662674407536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227925) (lf 7231817312605183361044) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7674584207470803320854) (lf 1335443)) (node (lf 56628540153895) (lf 1053967666459263076) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 954863182198407222) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030211084363) (lf 5903588682303826657288) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 112711552868493) (lf 3441009) (lf 828752502127362080) (lf 112711552868493)) (node (lf 3288719403) (lf 954868679756480536) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 1080966172667199546) (lf 62127843434569) (lf 62127843434569)) (node (lf 8855513644349823500462) (lf 6494019600652427411464) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 9060286504) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 11946721428) (lf 1116992771199516712) (lf 11946721428) (lf 11946721428)) (node (lf 50033349713947) (lf 1053958868151468104) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007675) (lf 7305604284502109274124) (lf 1007675) (lf 1007675))) (node (node (lf 4228128799) (lf 105557948629003) (lf 936857579513495614) (lf 4228128799)) (node (lf 1441187619047702560) (lf 8412535047308448284716) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7181475939) (lf 1080983764853276758) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 6125057704176870785044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 999900282413105174) (lf 11074084997)) (node (lf 22542605918217) (lf 94560953106456) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071986469458690250) (lf 666607515802435592) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 3506553) (lf 7305703374689027883040) (lf 1187975)) (node (lf 1450033) (lf 131948912115736) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 112163071524928) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177905) (lf 936849886690279432) (lf 16175177905) (lf 16175177905))) (node (node (lf 84022336846697872777953286) (lf 131948911853579) (lf 7453376409769309945894) (lf 84022336846697872777953286)) (node (lf 135802102669463) (lf 1008911876090232872) (lf 135802102669463) (lf 135802102669463)) (node (lf 999919527894007962) (lf 1035951066443415624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 828753600296828940) (lf 3162371) (lf 3162371))) (node (node (lf 4362346527) (lf 125353386082376) (lf 4362346527) (lf 4362346527)) (node (lf 14161584323) (lf 8265006130714777223212) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 9150639028225121796196) (lf 1876069) (lf 1876069)) (node (lf 3408169) (lf 7231916391796985692180) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1630343) (lf 3277151) (lf 7231844337501482516506) (lf 1630343)) (node (lf 6862972516324592599178) (lf 837764092583575576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 8634103147273783115830) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 7674521149379438624776) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 102263909990407) (lf 7453376406470775062560) (lf 2214731789)) (node (lf 106114751783085) (lf 1053965465221333016) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879364) (lf 8634031095177303195712) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 8781559980984648679432) (lf 2023651) (lf 2023651))) (node (node (lf 1261025489527685128) (lf 864791193341919286) (lf 7674755355251759988778) (lf 1261025489527685128)) (node (lf 34638576115755) (lf 13690912808) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 1053958874728317012) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227913) (lf 7453376395475658784780) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 128656551796842) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1080976072298594348) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 720658411603361814) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309873) (lf 7453376399873705295892) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 828750302432985110) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 136348502523990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 864791188845625398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1071947979034574886) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3391851) (lf 909828290133966874) (lf 106507)) (node (lf 130303739125925) (lf 102259413696536) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448523) (lf 1026922976333332538) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 828752500516749320) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 126452897726488) (lf 909828290805055524) (lf 1204243)) (node (lf 12550856883) (lf 1116987273641295912) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 13690912840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023655) (lf 828744804203675660) (lf 2023655) (lf 2023655))) (node (node (lf 4093861909) (lf 112162669420602) (lf 999906881764573252) (lf 4093861909)) (node (lf 35738356211759) (lf 1117018059967332392) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321437) (lf 8265123246295321624660) (lf 15101321437) (lf 15101321437)) (node (lf 3277079) (lf 8191048004439824875540) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1089541) (lf 3490121) (lf 7453232285785140805654) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1117018061242564708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142137864) (lf 1026920777310076982) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 58830516477995) (lf 7231754255613330292744) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7674584212968361459744) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1035933474257109016) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 8855419042361449857082) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129722499121) (lf 7453250292487068925960) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 13691346984) (lf 101166210334758) (lf 1220629)) (node (lf 30239992635415) (lf 954865381221548072) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584816600607743361050) (lf 125351037157448) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 893021) (lf 828750301761896460) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 1053947873035026443) (lf 7453376426261984362564) (lf 6375596059)) (node (lf 106115221553312) (lf 7084387488397454164012) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913024035) (lf 1117019159478976598) (lf 6913024035) (lf 6913024035)) (node (lf 3211553) (lf 7674584206371291693076) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 7674728322658879438870) (lf 13221601413)) (node (lf 1333088032240467976) (lf 4832165912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121510062301387) (lf 9150539923744552026166) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 7674512142180183867400) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 3375485) (lf 882806692772347936) (lf 1302667)) (node (lf 62126769446959) (lf 125358016593944) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1008911876090298432) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 909801896486092808) (lf 1007733) (lf 1007733))) (node (node (lf 100615985488019) (lf 94562832187399) (lf 8781559997477323096102) (lf 100615985488019)) (node (lf 1107986675685277862) (lf 1116998268757737512) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 761947) (lf 1053967664244621384) (lf 761947) (lf 761947)) (node (lf 3252619) (lf 828759097855049740) (lf 3252619) (lf 3252619))) (node (node (lf 6510092321) (lf 128649974579211) (lf 6510092321) (lf 6510092321)) (node (lf 15235342531) (lf 112161729347628) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 666607519493423112) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195179) (lf 882806691967041556) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 6125057707475405668378) (lf 40133852209157)) (node (lf 8633913991695749628042) (lf 1008900880973791256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117504253868195217548) (lf 9150620988537844842550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 6272586614173472079880) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 94567060045848) (lf 8191264183819008819232) (lf 3288473609)) (node (lf 132504104607917) (lf 1080989262411497496) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916741) (lf 1080969471202082880) (lf 14295916741) (lf 14295916741)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763))) (node (node (lf 6107127827) (lf 954863185889493046) (lf 882806693846089776) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 136353133035560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105784551419033653416149022) (lf 128656551526486) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 5903633724897170210836) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 116557561380948) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 1035922479141011500) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219142) (lf 882787998591647766) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522871) (lf 7674755343157132083220) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6051225692985136201750) (lf 90117)) (node (lf 12013838499) (lf 1080980468130512980) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 15504007367) (lf 747685507328426016) (lf 15504007367) (lf 15504007367))) (node (node (lf 79790579942186610048679940) (lf 3391845) (lf 7453223280784909303834) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 864791188308672536) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 62129856929839) (lf 7674539163777948139528) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 102263909990424) (lf 7453232293481722200100) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 819749693805658152) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295802005) (lf 8634085138372831739968) (lf 14295802005) (lf 14295802005)) (node (lf 958549) (lf 828743704692031500) (lf 958549) (lf 958549))) (node (node (lf 120409073868947) (lf 1008906381418037302) (lf 909823886718648368) (lf 120409073868947)) (node (lf 12550750362) (lf 1080980466318344232) (lf 12550750362) (lf 12550750362)) (node (lf 15101321423) (lf 1053965471798083680) (lf 15101321423) (lf 15101321423)) (node (lf 3162383) (lf 7674521155976508391444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597573) (lf 3195205) (lf 6125057705276382412822) (lf 1597573)) (node (lf 11611185285) (lf 1117012563684425818) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8265006136212335362102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 114361558327376) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1269899) (lf 3162479) (lf 7453367395972985421850) (lf 1269899)) (node (lf 130303739076749) (lf 1008908577555300376) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1008918479200059450) (lf 14966972619) (lf 14966972619)) (node (lf 16040943847) (lf 6494001586253917896712) (lf 16040943847) (lf 16040943847))) (node (node (lf 5570224147) (lf 136348502523928) (lf 7453367401470543560740) (lf 5570224147)) (node (lf 12416606373) (lf 954863182198259752) (lf 12416606373) (lf 12416606373)) (node (lf 16644833492) (lf 128656551526472) (lf 16644833492) (lf 16644833492)) (node (lf 206716307161204) (lf 6051225687487578062860) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10478020867438598586380) (lf 1035930175722176523) (lf 1071965575314260038) (lf 10478020867438598586380)) (node (lf 11732417495893935505438) (lf 7084369473998944649260) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305041) (lf 8634085149367948017748) (lf 15101305041) (lf 15101305041)) (node (lf 3522841) (lf 828750302298767380) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 7305703369191469744150) (lf 2483134469)) (node (lf 127005875298467) (lf 1117019159478976523) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 954875283403079734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245323) (lf 5534689829625983565832) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385041) (lf 3539315) (lf 7453232291282698944544) (lf 385041)) (node (lf 7449600047) (lf 116553870278680) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 8855446063959214129210) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792527724592) (lf 7453277314084833198088) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14295408773) (lf 123154362794024) (lf 999900283486847014) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 1080966172666970152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 1008926169741606984) (lf 122610245066955) (lf 122610245066955)) (node (lf 1933532) (lf 7674566187574735667212) (lf 1933532) (lf 1933532))) (node (node (lf 10805829783) (lf 116557292929096) (lf 8781587035567761784900) (lf 10805829783)) (node (lf 1597507) (lf 8486340038001930223660) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 9150612001129799385178) (lf 15369789603) (lf 15369789603)) (node (lf 3227941) (lf 7305658332095684329492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3490135) (lf 7674755344256643710998) (lf 73735)) (node (lf 90068884478223274941366282) (lf 123151745089560) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 8634058111277509328950) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 6051207670890045292552) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695879) (lf 3506557) (lf 1071957877122252832) (lf 1695879)) (node (lf 62125695672337) (lf 1026937269984591896) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 1116998268757803072) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 8781532959386884407304) (lf 974899) (lf 974899))) (node (node (lf 819742003734659206) (lf 94567328825388) (lf 909828291207708714) (lf 819742003734659206)) (node (lf 12953526455) (lf 123151745351720) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 1117019159478976584) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 891813890684928012) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454609) (lf 116561923891284) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042054213) (lf 1026915279751938092) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676901) (lf 909801899371872264) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 909808493555859476) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 828747003898052630) (lf 548871)) (node (lf 15235080355) (lf 123154362794070) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 9150666019036560490540) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 936836691275677728) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209030) (lf 3539301) (lf 6494019610548032061466) (lf 79791760605869320014209030)) (node (lf 90673421238059478307651596) (lf 981884780365135896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747535) (lf 8855301948771138011194) (lf 7449747535) (lf 7449747535)) (node (lf 13503521126143666995278) (lf 7305631303900850290696) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10805715081) (lf 9060401176) (lf 7453250307880231714852) (lf 10805715081)) (node (lf 3959873587) (lf 112161729118248) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 9150611986836148224064) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983751221386) (lf 1053942377691824182) (lf 7674737344151785357360) (lf 981886983751221386)) (node (lf 4094124077) (lf 131948912230440) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708908190) (lf 1117019165116268646) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293455) (lf 6272586620770541846548) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3211591) (lf 7231862349700968775702) (lf 1204363)) (node (lf 1368103) (lf 1053965467436007520) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8855301946572114755638) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644964582) (lf 5460866824533992112136) (lf 16644964582) (lf 16644964582))) (node (node (lf 3020038157) (lf 3342703) (lf 8191264180520473935898) (lf 3020038157)) (node (lf 1062944631225090188) (lf 1080966172666970136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 8265096210403906191418) (lf 16040845519) (lf 16040845519)) (node (lf 16040943791) (lf 7453232278088559411208) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 100064886702120) (lf 8191291207615796346916) (lf 14161191059)) (node (lf 12349489316) (lf 1035927976698888232) (lf 12349489316) (lf 12349489316)) (node (lf 1794139) (lf 1008922871206674504) (lf 1794139) (lf 1794139)) (node (lf 2039993) (lf 828747003226963980) (lf 2039993) (lf 2039993))) (node (node (lf 1302559) (lf 1080966174479351866) (lf 909834881834975294) (lf 1302559)) (node (lf 35738356162593) (lf 819749695953223724) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 9150621005030519259220) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293467) (lf 7453205263087864905748) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 891813891356016662) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1117021359777448042) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314784459) (lf 1080976072969682998) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411962027) (lf 6124985639985762959368) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 3424633) (lf 7453250305681208459296) (lf 647215)) (node (lf 11745452199) (lf 125351037042712) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670284) (lf 8855491099955487916090) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194289) (lf 882806691161735176) (lf 16175194289) (lf 16175194289))) (node (node (lf 30238650343447) (lf 128652189450280) (lf 7305793449980110340134) (lf 30238650343447)) (node (lf 101717107957911) (lf 954868679756480552) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867162) (lf 1080983764853276744) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2015454) (lf 738667308863750156) (lf 2015454) (lf 2015454))) (node (node (lf 14966579351) (lf 119856096297032) (lf 8781587036667273412678) (lf 14966579351)) (node (lf 5033746499) (lf 864785691287486508) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 9150621011627589025888) (lf 15772442819) (lf 15772442819)) (node (lf 3260711) (lf 7231889370199221420052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3473755) (lf 6272613645666841002010) (lf 1122439)) (node (lf 129205167038635) (lf 131948911853592) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 8634085132875273601078) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726117) (lf 7231799291609604079624) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574581133446) (lf 9060024331) (lf 7453367399271520305184) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 1053962166686400536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1117004870659801152) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 8781541966586139164680) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 1080958477897957420) (lf 7453367404769078444074) (lf 18143619751945)) (node (lf 136352328261814) (lf 131948912115752) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 116561923457108) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 909804095509348364) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079184) (lf 123158993657952) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289283) (lf 1116987273641525292) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 675621316220600340) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 7674728321559367811092) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 6051252714582900473878) (lf 286739)) (node (lf 1351717) (lf 128652189450326) (lf 1351717) (lf 1351717)) (node (lf 56630151012419) (lf 8264979114614571089974) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407143526599) (lf 91267720003622) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9195012228) (lf 3457383) (lf 828759098794573850) (lf 9195012228)) (node (lf 97318390292621) (lf 1080963973643681816) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 102260353335354) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 6125057697579801018376) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14027071633) (lf 123154362794008) (lf 7305703376888051138596) (lf 14027071633)) (node (lf 1532083) (lf 1026915279751708712) (lf 1532083) (lf 1532083)) (node (lf 65427317907479) (lf 9150639008433912496192) (lf 65427317907479) (lf 65427317907479)) (node (lf 2040055) (lf 5682272791614206427148) (lf 2040055) (lf 2040055))) (node (node (lf 4093911067) (lf 1116992772475125814) (lf 891820490707484740) (lf 4093911067)) (node (lf 499757) (lf 1035951066443415592) (lf 499757) (lf 499757)) (node (lf 1585320401457348640) (lf 1026937269984608340) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3162391) (lf 7305604288900155785236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3342663) (lf 828753600967917590) (lf 1597587)) (node (lf 30239724199971) (lf 1080989263955099748) (lf 30239724199971) (lf 30239724199971)) (node (lf 1477224663142154308) (lf 100061330079798) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 59930565173323) (lf 6124949611188743929864) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112711552835717) (lf 3457393) (lf 738678303980027936) (lf 112711552835717)) (node (lf 3288719399) (lf 981890277923356696) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 1116994970223034426) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 828755799051681800) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 4832165899) (lf 828759099599880230) (lf 12013756563)) (node (lf 12349374612) (lf 864793387331960872) (lf 12349374612) (lf 12349374612)) (node (lf 104576584825608357357961290) (lf 1080980466318344264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007725) (lf 7453178237092054122508) (lf 1007725) (lf 1007725))) (node (node (lf 6375612447) (lf 1008911878707740736) (lf 936859778536783934) (lf 6375612447)) (node (lf 1441187619047604256) (lf 8633895976193365557292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806307) (lf 1117012562409111638) (lf 6778806307) (lf 6778806307)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 891795194289569814) (lf 13221568645)) (node (lf 26940786663433) (lf 100059182333976) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478226456714) (lf 8412670160794827784246) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1071986469458690218) (lf 7231790284410349322248) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 3539321) (lf 7453277327278972731424) (lf 1302673)) (node (lf 26941189365801) (lf 136347495497752) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080987069898670224) (lf 954868679756546112) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057660081) (lf 999900281473581064) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517438318590189256710) (lf 136348770959400) (lf 7674737338654227218470) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1026926274868150312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1053965465221333064) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 125353654517832) (lf 4362346521) (lf 4362346521)) (node (lf 15235326147) (lf 8633941012189639344172) (lf 15235326147) (lf 15235326147)) (node (lf 13134604257418382426180) (lf 9150666049822886068324) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457321) (lf 7305703368091958116372) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3318163) (lf 7305631313796454940698) (lf 1122313)) (node (lf 8633859947400709554314) (lf 864785690750451736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 8855464076158700388406) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177933) (lf 8191029983444245594120) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 9060401163) (lf 7674737335355692335136) (lf 3288473613)) (node (lf 132503030849709) (lf 1080987063388209176) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308438262509879316) (lf 9150539929242110165056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023635) (lf 8191291192222633558024) (lf 2023635) (lf 2023635))) (node (node (lf 1261025489527668744) (lf 100064618414134) (lf 8191264189316566958122) (lf 1261025489527668744)) (node (lf 34638576050203) (lf 123158993305640) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001951) (lf 1080980472492589140) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260681) (lf 7674737324360576057356) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 131955086647408) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1117004869317623852) (lf 117111747289221) (lf 117111747289221)) (node (lf 65428391780391) (lf 720658412006014998) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359031) (lf 7674737328758622568468) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 7231844335302459260950) (lf 1106053)) (node (lf 10773348921001831055364) (lf 136348770959446) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 918839889314185270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128805) (lf 101166881873968) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 3441003) (lf 936849887898239002) (lf 221195)) (node (lf 130303739125901) (lf 112162668757016) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 1035930175722291258) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 7231862342004387381256) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 126450682494987) (lf 936849888569327652) (lf 1543675923)) (node (lf 12282388643) (lf 837769590141796392) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 119860458373192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023607) (lf 7231799293808627335180) (lf 2023607) (lf 2023607))) (node (node (lf 2214764557) (lf 102263641784378) (lf 1071964475802632260) (lf 2214764557)) (node (lf 35738356211743) (lf 1117019159478976552) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212113) (lf 8634058127770183745620) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293463) (lf 6051252713483388846100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7674593214670058078230) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 1053968763756265483) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1035927976699035702) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 7305541231908302716936) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918828891648401546) (lf 3391859) (lf 6272640670563140157472) (lf 918828891648401546)) (node (lf 4228243499) (lf 1053947873035026456) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540187664) (lf 9150566947541339553850) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792662171728) (lf 8191120055436793167880) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677893637) (lf 116557561364520) (lf 882806693175001126) (lf 1677893637)) (node (lf 34638307581975) (lf 102260353220648) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 126450683002952) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 892989) (lf 720652910354235404) (lf 892989) (lf 892989))) (node (node (lf 4228112407) (lf 1053947875249963072) (lf 7674737355146901635140) (lf 4228112407)) (node (lf 12953518256) (lf 837764093523214380) (lf 12953518256) (lf 12953518256)) (node (lf 106993846205060452603936802) (lf 1080992560946430038) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3244321) (lf 8191093040436098662420) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 8191237156723686408214) (lf 11074183301)) (node (lf 1333091880732491784) (lf 13690535960) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130306155323595) (lf 1035927976699150390) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 8191020976244990836744) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 3391869) (lf 891813892027105312) (lf 1433739)) (node (lf 35737416605737) (lf 128656551526424) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1026926274868215872) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7305793433487435923464) (lf 958547) (lf 958547))) (node (node (lf 819742003734659206) (lf 94567060275244) (lf 8191291208715307974694) (lf 819742003734659206)) (node (lf 1107986675685277846) (lf 13690798120) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321749) (lf 1080989262411497544) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 792710504392294412) (lf 3260675) (lf 3260675))) (node (node (lf 35736342700049) (lf 131950455947336) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 954857684640268332) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382180388) (lf 666607519896076296) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3244331) (lf 891813891221798932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 6272631660065350516762) (lf 22541666230281)) (node (lf 1417261) (lf 1035922479140667416) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8855491097756464660534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906480301) (lf 828747002958528520) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957257) (lf 94567328481304) (lf 8781559994178788212768) (lf 5435957257)) (node (lf 132504104607889) (lf 1053968763756265496) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916693) (lf 1116998268757917760) (lf 14295916693) (lf 14295916693)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 6107389979) (lf 100064618528822) (lf 891813893100847152) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 981901273039798312) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12913153249393756454942) (lf 131955086458966) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195149) (lf 828744804740546580) (lf 3195149) (lf 3195149))) (node (node (lf 3422871587) (lf 981901276328181844) (lf 3422871587) (lf 3422871587)) (node (lf 954875284410613892) (lf 1080958476085805100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219110) (lf 765696606900404250) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359035) (lf 8191264177221939052564) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 6125012669280108625942) (lf 155653)) (node (lf 15235063971) (lf 1117009265149542484) (lf 15235063971) (lf 15235063971)) (node (lf 43435608825923) (lf 8855473077860397006892) (lf 43435608825923) (lf 43435608825923)) (node (lf 15504007335) (lf 792721503602212896) (lf 15504007335) (lf 15504007335))) (node (node (lf 79791760533807327459983364) (lf 3424613) (lf 6272640667264605274138) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 100060390408216) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465227) (lf 8043645209526441345082) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 6272613635771236352008) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715085) (lf 9060286488) (lf 6494019616045590200356) (lf 10805715085)) (node (lf 1080969475564880016) (lf 837764092583575592) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510330671253) (lf 8855446067257749012544) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 666609714825691148) (lf 2023543) (lf 2023543))) (node (node (lf 837756402512576650) (lf 1026920779927552054) (lf 7305793455477668479024) (lf 837756402512576650)) (node (lf 102816283967642) (lf 1117009263874179112) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321375) (lf 1053967670821339236) (lf 15101321375) (lf 15101321375)) (node (lf 3211535) (lf 8191029990041315360788) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3227973) (lf 6272631657866327261206) (lf 1204359)) (node (lf 15369347237) (lf 1026943869671735392) (lf 15369347237) (lf 15369347237)) (node (lf 126457193447558) (lf 8412580088802280210486) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549855972) (lf 936856482887630916) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1400971) (lf 3260783) (lf 7453376403172240179226) (lf 1400971)) (node (lf 792728653582860428) (lf 1026922976333217816) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1053954475473846330) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 828753600028393480) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 136348770959384) (lf 7453376408669798318116) (lf 10134659219)) (node (lf 12416606357) (lf 981884780365135912) (lf 12416606357) (lf 12416606357)) (node (lf 2031828) (lf 131955086458952) (lf 2031828) (lf 2031828)) (node (lf 206716307161204) (lf 6125012663782550487052) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10478164998020239933460) (lf 1035930178205564986) (lf 936859785516154954) (lf 10478164998020239933460)) (node (lf 11732417495893667069982) (lf 819749695013699628) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101304993) (lf 8855446078252865290324) (lf 15101304993) (lf 15101304993)) (node (lf 3195163) (lf 720657308400746516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 7453277321781414592534) (lf 4630618117)) (node (lf 819750800901554310) (lf 1117019160754192486) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 1008918478931623990) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407546245291) (lf 5682263782215928414216) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647185) (lf 3252619) (lf 7674593220167616217120) (lf 647185)) (node (lf 11879702699) (lf 5771952152) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 9150593969139103825978) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194349) (lf 7674638242969750470664) (lf 16175194349) (lf 16175194349))) (node (node (lf 116558232961156) (lf 123154631229480) (lf 1071957877524906022) (lf 116558232961156)) (node (lf 11437512780695877238806) (lf 1116994970222805032) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 1026940568519524424) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577847519) (lf 8191075021639542636556) (lf 16577847519) (lf 16577847519))) (node (node (lf 14966595743) (lf 9060401224) (lf 7674755370644922777670) (lf 14966595743)) (node (lf 4765294659) (lf 8633913990591875072044) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 9150621008329054142554) (lf 15772475619) (lf 15772475619)) (node (lf 3162407) (lf 7453232284685629177876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3359067) (lf 8191264178321450680342) (lf 188423)) (node (lf 90068884532267570048622602) (lf 125351036780568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 8855419040162426601526) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 6124994647185017716744) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 3539325) (lf 891800691847708704) (lf 1433759)) (node (lf 35737416572945) (lf 1053958868151468056) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 954875284074168384) (lf 14295916739) (lf 14295916739)) (node (lf 1007715) (lf 7453376393276635529224) (lf 1007715) (lf 1007715))) (node (node (lf 18143619768341) (lf 981879286095626284) (lf 936849888971980842) (lf 18143619768341)) (node (lf 16711622839) (lf 125351037042728) (lf 16711622839) (lf 16711622839)) (node (lf 14832853197) (lf 1080992560946430024) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023))) (node (node (lf 105563922088080) (lf 13691314262) (lf 105563922088080) (lf 105563922088080)) (node (lf 11953868501719538221060) (lf 1035922479140896812) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369543845) (lf 909801899774525448) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 936830091722735636) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 693636810148102166) (lf 155659)) (node (lf 12013887651) (lf 123154631229526) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 7084387493895012302902) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 792724801734443046) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 3359079) (lf 828755800259641370) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 1008906378532012056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214727) (lf 9150449853951027707962) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 7453205256490795139080) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 9328836632) (lf 828759099465662500) (lf 11879456905)) (node (lf 3959840803) (lf 954857684640038952) (lf 3959840803) (lf 3959840803)) (node (lf 47834326425623) (lf 8634112159970596012096) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 1080963975187660854) (lf 108863999754302) (lf 8043618172539877081226)) (node (lf 499771) (lf 136347495612456) (lf 499771) (lf 499771)) (node (lf 1843297) (lf 1080992567120494698) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 828747003763834900) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3227975) (lf 7305649325995941199894) (lf 1335435)) (node (lf 56627600613411) (lf 1117015862219309152) (lf 56627600613411) (lf 56627600613411)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964580) (lf 5534653800828964536328) (lf 16644964580) (lf 16644964580))) (node (node (lf 3020005381) (lf 3375473) (lf 8781559990880253329434) (lf 3020005381)) (node (lf 1062946280693858444) (lf 1116994970222805016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 9150539925943575281722) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 7674593206973476683784) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 102263909990440) (lf 6494019617145101828134) (lf 10403111059)) (node (lf 12349489300) (lf 1053942375476805672) (lf 12349489300) (lf 12349489300)) (node (lf 51133398212635) (lf 1026937269984591944) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007723) (lf 693631312589963276) (lf 1007723) (lf 1007723))) (node (node (lf 2214846491) (lf 1116994971498381370) (lf 999906875724562494) (lf 2214846491)) (node (lf 35738221944865) (lf 8043600165833586163756) (lf 35738221944865) (lf 35738221944865)) (node (lf 1859683) (lf 9150639019429028773972) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 7674566191972782178324) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 909828289865531414) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1117024658043895920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 1117004869988712502) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 6493920521460625080328) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 828759099197227040) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 126450682888216) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 9150639005135377612858) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507191877809) (lf 891813890416492552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836387863) (lf 131948911853575) (lf 7674728331454972461094) (lf 47830836387863)) (node (lf 101717107859607) (lf 105558888153128) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253801626) (lf 1117012562409111624) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1949918) (lf 7453223273088327909388) (lf 1949918) (lf 1949918))) (node (node (lf 999887088878043286) (lf 123154362794056) (lf 8191291228506517274698) (lf 999887088878043286)) (node (lf 13356277955) (lf 918839888643096620) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 9150666047623862812768) (lf 15772442787) (lf 15772442787)) (node (lf 3309863) (lf 7453250299084138692628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3490139) (lf 828750302701420570) (lf 1237127)) (node (lf 129205167055019) (lf 136347495235608) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 8855446061760190873654) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 7305586267904576503816) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187857) (lf 100064886702087) (lf 7674728328156437577760) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 1026943867054456856) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 981901281160872082) (lf 8043735284817523802176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 811059) (lf 7674755336560062316552) (lf 811059) (lf 811059))) (node (node (lf 1261025489527685140) (lf 1116987274916986924) (lf 7453376411968333201450) (lf 1261025489527685140)) (node (lf 1531963) (lf 136347495497768) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329612) (lf 981901280690258004) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178761) (lf 7305793435686459179020) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880453079184) (lf 125358016913508) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1035940076024807468) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808365607) (lf 936830094205911060) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244337) (lf 8191237155624174780436) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 6125039690877872898070) (lf 548883)) (node (lf 55528357437477) (lf 131950455947350) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687883331) (lf 8633913996089433210934) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 891803993939427366) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9664798854) (lf 3539303) (lf 7453277323980437848090) (lf 9664798854)) (node (lf 130304007577771) (lf 1116992771199516696) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 981886979388538938) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 6272631650169745866760) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027202705) (lf 123154631229464) (lf 101166076117028) (lf 14027202705)) (node (lf 1466531) (lf 1053936877918584872) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 9150666030031676768320) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 5903633720499123699724) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241394715) (lf 102263641669690) (lf 909834889216999492) (lf 6241394715)) (node (lf 35738356244535) (lf 1080987063388209192) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600452128) (lf 1053958868151484500) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211543) (lf 7453178241490100633620) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3424585) (lf 7231871356900223533078) (lf 1597603)) (node (lf 56628540137507) (lf 1080989264223535204) (lf 56628540137507) (lf 56628540137507)) (node (lf 1477220814650114056) (lf 981884780365283382) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 59930565173291) (lf 6272523563778688778248) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 774698310208405636) (lf 3482023) (lf 7305649331493499338784) (lf 774698310208405636)) (node (lf 4228259887) (lf 1008911876090232856) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 8265123232001670463546) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 7231889363602151653384) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161240211) (lf 9328721960) (lf 7305703377987562766374) (lf 14161240211)) (node (lf 1499191) (lf 102259413696552) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1117009263874179144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007709) (lf 7674539165976971395084) (lf 1007709) (lf 1007709))) (node (node (lf 2080595991) (lf 1008911878976176192) (lf 999910174259494974) (lf 2080595991)) (node (lf 1441187618913386528) (lf 8855256905078282829868) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181492323) (lf 1080987063388209238) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 7305649324896429572116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 909809593067487254) (lf 10000375941)) (node (lf 26940786647049) (lf 102258474024984) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 8486457137089800208438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458493610) (lf 7305577260705321746440) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 3187075) (lf 8191147090228696973344) (lf 1433745)) (node (lf 35737416622125) (lf 116561923440664) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898653840) (lf 105558888218688) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16174948529) (lf 1071957875511640072) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546408279848181766) (lf 819749699509993516) (lf 7674755353052736733222) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 1053947873035026472) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321755) (lf 1080987063388209224) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))) (node (node (lf 6509830169) (lf 126452897726536) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 8855301941074556616748) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426148) (lf 9150639029324633423974) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522857) (lf 7453277320681902964756) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13745036271621) (lf 3342687) (lf 7453205266386399789082) (lf 13745036271621)) (node (lf 8633913991695816810634) (lf 94562832187416) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130305886822541) (lf 9150611981338590085174) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177901) (lf 5903651732698609958920) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 9060024344) (lf 8191246169420499304480) (lf 5435957261)) (node (lf 132504104607919) (lf 1117015860944044056) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509764628) (lf 1008911876090413120) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 100064886849590) (lf 8781559999676346351658) (lf 1269787)) (node (lf 32439015923739) (lf 125358016593960) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 1117009269511618644) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 7674755338759085572108) (lf 3293449) (lf 3293449))) (node (node (lf 2885984291) (lf 131955086680176) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 8265096202707324796972) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 101165137043478) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 7305631311597431685142) (lf 1138821)) (node (lf 11611185315) (lf 1008926172627337306) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 7822284278442500816950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711999717) (lf 101166881923120) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 3457387) (lf 999900282681540634) (lf 352267)) (node (lf 97318390243469) (lf 954865381221548056) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 1053944574500208698) (lf 14966989007) (lf 14966989007)) (node (lf 16175194343) (lf 7305649318299359805448) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 128651921014808) (lf 1071957877390688292) (lf 1812111379)) (node (lf 12282388627) (lf 864791188308672552) (lf 12282388627) (lf 12282388627)) (node (lf 16711950549) (lf 123158993305672) (lf 16711950549) (lf 16711950549)) (node (lf 16577781943) (lf 7305586270103599759372) (lf 16577781943) (lf 16577781943))) (node (node (lf 4093911061) (lf 981886982677020730) (lf 909835988728627270) (lf 4093911061)) (node (lf 34638576148527) (lf 1080992560946429992) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 9150566961834990714964) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 6125039689778361270292) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 828755799991205910) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 1053968765970890854) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979607107) (lf 1053942375476953142) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176133265261609002) (lf 7453115184498247565320) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 918828891447050372) (lf 3424627) (lf 828753601639006240) (lf 918828891447050372)) (node (lf 7449468971) (lf 1080969471201902616) (lf 7449468971) (lf 7449468971)) (node (lf 12396716473473078771728) (lf 8412724206189379584058) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662171696) (lf 828759097586614280) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5704458261) (lf 9060401192) (lf 891813892429758502) (lf 5704458261)) (node (lf 65425170161703) (lf 981886979388424232) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610379350219) (lf 128649974693960) (lf 122610379350219) (lf 122610379350219)) (node (lf 761917) (lf 7231844329804901122060) (lf 761917) (lf 761917))) (node (node (lf 6375596055) (lf 1116998269764829248) (lf 8191246189211708604484) (lf 6375596055)) (node (lf 12953518240) (lf 918836590108164140) (lf 12953518240) (lf 12953518240)) (node (lf 15504023779) (lf 1117024657037197398) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 6494001592850987663380) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 7453376400973216923670) (lf 13221666949)) (node (lf 1400875) (lf 116553870016536) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1053942375477067830) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194667) (lf 8781316786604770230280) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695883) (lf 3416479) (lf 909828290536620064) (lf 1695883)) (node (lf 26941055115281) (lf 131955086458904) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 1035933474257174592) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7453367386077380771848) (lf 958515) (lf 958515))) (node (node (lf 86871553228934) (lf 94567328710700) (lf 7453277332776530870314) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 116553870278696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 1117018059967332424) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 7231916387398939181068) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293657) (lf 131950724382792) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 94563771940908) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 738665113934135304) (lf 15369789637) (lf 15369789637)) (node (lf 3260715) (lf 909828289731313684) (lf 3260715) (lf 3260715)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 6493992588950267789338) (lf 40133852274697)) (node (lf 26941055131685) (lf 1053936877918584856) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 9150639002936354357302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 693629113566707720) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 102258473893895) (lf 6272640672762163413028) (lf 3288604689)) (node (lf 864788446912544912) (lf 1080992560946429976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 117112149942421) (lf 9150566950839874437184) (lf 117112149942421) (lf 117112149942421)) (node (lf 135255098540210) (lf 6124985642184786214924) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 50031738740763) (lf 100064886964278) (lf 909828291610361904) (lf 50031738740763)) (node (lf 102816351084699) (lf 1008922871206674472) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393488019486) (lf 136353133035606) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244301) (lf 7231799298206673846292) (lf 3244301) (lf 3244301))) (node (node (lf 6644097059) (lf 1008922874092453972) (lf 6644097059) (lf 6644097059)) (node (lf 1026932878448541828) (lf 1116987273641639980) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400238163494748198) (lf 909811794976522266) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391803) (lf 8781559987581718446100) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 6272586621870053474326) (lf 286725)) (node (lf 11476983971) (lf 119855827861590) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 9150620983040286703660) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577847527) (lf 101165808132128) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 3457381) (lf 828753601236353050) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 112162400288792) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 8265006138411358617658) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 828750301493461000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 13691314200) (lf 765702100767555620) (lf 11879456909)) (node (lf 1080969475564863632) (lf 864785690750451752) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 990909030104334484) (lf 9150593972437638709312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590588432522) (lf 1035927978913873974) (lf 7674728336952530599984) (lf 981871590588432522)) (node (lf 102816283967642) (lf 123151745466408) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070927) (lf 1080989268585611364) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 5903651739295679725588) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3342661) (lf 6493992586751244533782) (lf 1335431)) (node (lf 15369281669) (lf 1035951068658057312) (lf 15369281669) (lf 15369281669)) (node (lf 126457663250566) (lf 8486367065097252634678) (lf 126457663250566) (lf 126457663250566)) (node (lf 16108011748) (lf 999906877268279364) (lf 16108011748) (lf 16108011748))) (node (node (lf 1663115) (lf 3285391) (lf 7674737332057157451802) (lf 1663115)) (node (lf 1062946280693907620) (lf 1035930175722176536) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 1080976073238118458) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 7231871349203642138632) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 100064618266664) (lf 7674737337554715590692) (lf 10403094675)) (node (lf 12013838485) (lf 1008906378532012072) (lf 12013838485) (lf 12013838485)) (node (lf 2031840) (lf 136353133035592) (lf 2031840) (lf 2031840)) (node (lf 25233924212) (lf 6272586616372495335436) (lf 25233924212) (lf 25233924212))) (node (node (lf 10478164998020239933452) (lf 1053944574500093963) (lf 999913478834339920) (lf 10478164998020239933452)) (node (lf 11732412989545260630046) (lf 918834391084875820) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890896033) (lf 9150593983432754987092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 7231844334202947633172) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 101165136592918) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1080992562489983082) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 1026932877441138742) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307900137643) (lf 5903624711100845686792) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385055) (lf 3375481) (lf 8191102054232423186464) (lf 385055)) (node (lf 11879702695) (lf 119852807815192) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 9150611983537613340730) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107185) (lf 8191147077034557440008) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 126450682626059) (lf 891803990382592038) (lf 1237015)) (node (lf 11437512784544503480342) (lf 105557948629032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245001371) (lf 1035947767908483144) (lf 122610245001371) (lf 122610245001371)) (node (lf 16510730462) (lf 6272631652368769122316) (lf 16510730462) (lf 16510730462))) (node (node (lf 10671579287) (lf 119852807815175) (lf 8191264204709729747014) (lf 10671579287)) (node (lf 5033730115) (lf 8855274919476792344620) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 9150639022727563657306) (lf 15504007363) (lf 15504007363)) (node (lf 3211559) (lf 7674593213570546450452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3391835) (lf 8781559988681230073878) (lf 319495)) (node (lf 90068884532267569981440010) (lf 126450682626072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 9150566945342316298294) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 6493929528659879837704) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 3383707) (lf 909815090625626144) (lf 1695903)) (node (lf 62126769446953) (lf 1080980466318344216) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 981896881838440512) (lf 14295916691) (lf 14295916691)) (node (lf 1007699) (lf 7674737322161552801800) (lf 1007699) (lf 1007699))) (node (node (lf 13745439023113) (lf 1035922479140667403) (lf 909820588183765034) (lf 13745439023113)) (node (lf 136902151184567) (lf 126450682888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1117021358502264904) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 936849886958714892) (lf 3514795) (lf 3514795))) (node (node (lf 123156108132496) (lf 13691347030) (lf 123156108132496) (lf 123156108132496)) (node (lf 11953940559313576148996) (lf 1053936877918814252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497435301) (lf 666609718516678668) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 7305793440084505690132) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 7231817313704694988822) (lf 286731)) (node (lf 15235113123) (lf 126452897726550) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 837769591081353270) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781927) (lf 101166210785318) (lf 16577781927) (lf 16577781927))) (node (node (lf 79174032212100) (lf 3408231) (lf 765696603209416730) (lf 79174032212100)) (node (lf 90673421238059478307602444) (lf 1026920777309929496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 112162668871738) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666798638) (lf 7674566185375712411656) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14026940553) (lf 119855827861528) (lf 792723698531827748) (lf 14026940553)) (node (lf 3959840787) (lf 94563771711528) (lf 3959840787) (lf 3959840787)) (node (lf 65427317907527) (lf 9150620994035402981440) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798647) (lf 8191020978444014092300) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813717) (lf 1080963975456096310) (lf 111063023042622) (lf 2214813717)) (node (lf 4362575917) (lf 1080983764853276712) (lf 4362575917) (lf 4362575917)) (node (lf 53332689952801) (lf 1117021364139524202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 693635710636474388) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3260743) (lf 7453223278585886048278) (lf 1597579)) (node (lf 30239724216359) (lf 1035953265466703883) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 112162400436278) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 5682227753418909384712) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 6272631663363885400096) (lf 9887652990688889487364)) (node (lf 1433647) (lf 105557948629016) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1008908577555529786) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 8191102041038283653128) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 105562444922920) (lf 828755801064947750) (lf 12013723795)) (node (lf 101167016476820) (lf 1080963973643681832) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232909840411) (lf 1035944469373550664) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007707) (lf 7231817308207136849932) (lf 1007707) (lf 1007707))) (node (node (lf 2214846487) (lf 105562176553024) (lf 909835981346619454) (lf 2214846487)) (node (lf 1441187619047702576) (lf 8264961094718503436332) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6913040483) (lf 9150666041026793046100) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 8191075026037589147668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 936849887629803542) (lf 10000343173)) (node (lf 26940786663461) (lf 1117024658312331376) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 8043735279319965663286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207851638955) (lf 828743704423596040) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 3473785) (lf 7231916398394055458848) (lf 1187979)) (node (lf 16040452263) (lf 128649974579224) (lf 16040452263) (lf 16040452263)) (node (lf 1080978823360118928) (lf 9150666026733141884986) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175177937) (lf 909828288926007304) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447000599) (lf 131950455947304) (lf 8191237165519779430438) (lf 47832447000599)) (node (lf 135802102669479) (lf 981890277923356712) (lf 135802102669479) (lf 135802102669479)) (node (lf 990912328639266970) (lf 1026943867054456904) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16510730462) (lf 6272640659568023879692) (lf 16510730462) (lf 16510730462))) (node (node (lf 1318945) (lf 123154631229512) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 864785692227010604) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 9150621013826612281444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326247) (lf 828759098391920660) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3162463) (lf 720660606935629850) (lf 1368199)) (node (lf 129205167022243) (lf 819749693805658136) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301325) (lf 9150593966940080570422) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 7453160220494521352200) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 100064618266635) (lf 8191237162221244547104) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 1035951066443415576) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 8191264170624869285896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261021641035644936) (lf 837769595577647158) (lf 7674737340853250474026) (lf 1261021641035644936)) (node (lf 34638710399003) (lf 116561923440680) (lf 34638710399003) (lf 34638710399003)) (node (lf 1826911) (lf 1008922878454530132) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7453367388276404027404) (lf 3211529) (lf 3211529))) (node (node (lf 123158188531856) (lf 126457528238091) (lf 123158188531856) (lf 123158188531856)) (node (lf 125908377182403) (lf 1053954474534322220) (lf 125908377182403) (lf 125908377182403)) (node (lf 56631493189671) (lf 936830094608564244) (lf 56631493189671) (lf 56631493189671)) (node (lf 3260721) (lf 8781532965983954173972) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 6493974572352735019030) (lf 548899)) (node (lf 10773096719422698307588) (lf 131950724382806) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630687948871) (lf 9150422830154240180278) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 936839990213214246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3359083) (lf 882806692369694746) (lf 1138699)) (node (lf 95119232770189) (lf 864793387331960856) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1008908577555415098) (lf 7449862223) (lf 7449862223)) (node (lf 16175194347) (lf 6493992579054663139336) (lf 16175194347) (lf 16175194347))) (node (node (lf 7674638256168252833928) (lf 125353386082328) (lf 882806693040783396) (lf 7674638256168252833928)) (node (lf 1466515) (lf 1080958476085461032) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 116561923440712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130743) (lf 6493929530858903093260) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111373) (lf 102263910105146) (lf 936856486981271620) (lf 1812111373)) (node (lf 35738356244511) (lf 1117015860944044072) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401323032608) (lf 1117009263874195540) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227927) (lf 7674539170375017906196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1117018060974129252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154248) (lf 1008906378532159542) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 61030076604459) (lf 828739306377019400) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918813498284261508) (lf 3539313) (lf 7453223284083444187168) (lf 918813498284261508)) (node (lf 7449485359) (lf 1026926274868150296) (lf 7449485359) (lf 7449485359)) (node (lf 62127843385361) (lf 8634058113476532584506) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 7305676339897124077576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 13691314216) (lf 7453277330577507614758) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 112162668757032) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357895706) (lf 123151745466440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007677) (lf 6272613637970259607564) (lf 1007677) (lf 1007677))) (node (node (lf 4228112411) (lf 1053947873035026439) (lf 1071967769371164734) (lf 4228112411)) (node (lf 106115288670369) (lf 9150404810258172526636) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024067) (lf 1080990361923141718) (lf 6913024067) (lf 6913024067)) (node (lf 3178785) (lf 7453223277486374420500) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3473749) (lf 7305793441184017317910) (lf 11074117765)) (node (lf 1333091880732508196) (lf 105557411561496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082885) (lf 8634031089679745056822) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 7453151213295266594824) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 3219847) (lf 101165807681568) (lf 1695889)) (node (lf 62125695688745) (lf 123158993305624) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 981890277923422272) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 891787497708175368) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546408279781031942) (lf 837764098019508268) (lf 8191264187117543702566) (lf 84023517546408279781031942)) (node (lf 828762948696850582) (lf 1080969471201902632) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241869909) (lf 1035953265466703944) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 128651921014856) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 9150449846254446313516) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 9150666053121420951658) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162411) (lf 7674638249566820237332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666164741) (lf 3408225) (lf 7674566195271317061658) (lf 22541666164741)) (node (lf 8633913990596238000266) (lf 112161729118232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 8634112154473037873206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 6125012661583527231496) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 9328459800) (lf 7674755349754201849888) (lf 2214731785)) (node (lf 106114751766673) (lf 1053967664244621336) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804051) (lf 1053947873035206720) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795))) (node (node (lf 3959676955) (lf 112162400985142) (lf 101166881423408) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 131955086458920) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909938719) (lf 125358016594006) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326217) (lf 5682272796012252938260) (lf 3326217) (lf 3326217))) (node (node (lf 3422855203) (lf 136353133191288) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 9150539918246993887276) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 882787998188994582) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424567) (lf 8781541973183208931348) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7453205264187376533526) (lf 1204357)) (node (lf 125905692565667) (lf 1035947767908483083) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 864791189785149494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081639) (lf 108864000188486) (lf 16712081639) (lf 16712081639))) (node (node (lf 614411) (lf 3506539) (lf 909811792090742810) (lf 614411)) (node (lf 130304007577765) (lf 102260353220632) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 1080966172667084858) (lf 16040730831) (lf 16040730831)) (node (lf 16175194319) (lf 7453223270889304653832) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812127763) (lf 128652189450264) (lf 909817289648881700) (lf 1812127763)) (node (lf 12550824099) (lf 100060390408232) (lf 12550824099) (lf 12550824099)) (node (lf 16644833492) (lf 125358016593992) (lf 16644833492) (lf 16644833492)) (node (lf 2039929) (lf 7453160222693544607756) (lf 2039929) (lf 2039929))) (node (node (lf 6241394709) (lf 1008908580441292858) (lf 936857586492899398) (lf 6241394709)) (node (lf 34638576148511) (lf 1117021358502264872) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321377) (lf 8412724220483030745172) (lf 15101321377) (lf 15101321377)) (node (lf 3424537) (lf 6272613642368306118676) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 7453250300183650320406) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 1080963973643829302) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261412394) (lf 7674476113383164837896) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 139275) (lf 3473779) (lf 7231871362397781671968) (lf 139275)) (node (lf 4228243495) (lf 1116998268757737496) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 8486511182484352008250) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 7231916385199915925512) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182981044251920580612) (lf 9328836648) (lf 909828290939273254) (lf 10182981044251920580612)) (node (lf 11437260579116744491030) (lf 1008908577555300392) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350171) (lf 131948912230472) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020074998952721350716) (lf 7305631306099873546252) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6375858207) (lf 13691314248) (lf 8781541999571487998020) (lf 6375858207)) (node (lf 12953452704) (lf 837764094462738476) (lf 12953452704) (lf 12953452704)) (node (lf 15772459235) (lf 8634085152666482901082) (lf 15772459235) (lf 15772459235)) (node (lf 3178789) (lf 828753600833699860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 7674737329858134196246) (lf 13221798021)) (node (lf 58827831877675) (lf 5771690008) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793849541) (lf 1080963973643943990) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742821) (lf 5682272789415183171592) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302663) (lf 3441021) (lf 936849888300892192) (lf 1302663)) (node (lf 62125695672361) (lf 136353133035544) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151171) (lf 1053947873035092032) (lf 5839151171) (lf 5839151171)) (node (lf 1007735) (lf 7674728314962298044424) (lf 1007735) (lf 1007735))) (node (node (lf 100065692762246) (lf 112161729896492) (lf 882806693443436586) (lf 100065692762246)) (node (lf 1107986675685179542) (lf 5771952168) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 761941) (lf 1053968763756265544) (lf 761941) (lf 761941)) (node (lf 3318163) (lf 7305703363693911605260) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 136348502523976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 981879282807144492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789605) (lf 891787500862357512) (lf 15369789605) (lf 15369789605)) (node (lf 3309867) (lf 936849887495585812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 828752501724708890) (lf 40134926016521)) (node (lf 26941055131661) (lf 1080958476085461016) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 9150666024534118629430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 7305604282303086018568) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 102263641554968) (lf 828753601907441700) (lf 5436088337)) (node (lf 1080969475564880044) (lf 1117021358502264856) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804037) (lf 8412724209487914467392) (lf 14832804037) (lf 14832804037)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 85232590957989897410068490) (lf 981884783653765174) (lf 936849889374634032) (lf 85232590957989897410068490)) (node (lf 12550815914) (lf 1026937269984591912) (lf 12550815914) (lf 12550815914)) (node (lf 123710025195727) (lf 1080983771027472474) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 7305586274501646270484) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 1035944469373550603) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 9150566939844758159404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012120989734) (lf 909811795379175450) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3440955) (lf 8191291198819703324692) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p38882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4440f352ad819a4ab40a94455814e11529b0c06f058e03aa9afc43109714d6e0db809b26b54d7619d9292a6b7047c19d92e0a6b3035c1825357807602ba9aad2e30fb54d46242806307964d429a9c06326a310bc20d534da69a03329a7c84709754d363c392e3010d4bfe031803f03ea4bfc133478d8f1a03329a5c06302d2054a9a4c63708850dbe1b791f0a68f0cd4122531b8b1e4c6a9a2d2e310951d660318758a6871e0c0665341a51208e2996d32d019922ee46e88bb0ddd4cfe36a8304a67b018c128803f01054cee1b983a0a6734b8c3f64421879a108299bc16901ee094c1599292a66b0eac17753338b1e12fa998c1ab01a6039434883a50d664cbe1d48304a527018c95e88730f9a08dc009800725254af603187750f364af2955d2ab04794cb63c4880d914e2032995c6d506014a66066929903bd4a6e00c80cd25361d52994c8730fbd4c9e03681cb02b920964628824a64b1b2c9024833902220ca991c6cb06094c86407931f90e61eaa953d2a701994c763c280cca407033490184b8a637033425f9203a4061e0a98cd30307694c5e971877ca62b047c0a8426186e60982989c55509ba15c429a527d80de49f2988c09d04c14c3e1c782db07691ff646e87fca61b229c3ee530b86c60d6a984c84f10221e02983c107053a0bf2982c0a1020e0a7496853039196205a3afc75f109d4c061098330a5ff1f7c00c88730eb94bf616382448e471c8c97dc73f1192237446d47d3916a1f4a97cc0d301be4ada392c6ff09b6155c39247678ece216293ec2c724f9219e46e886690274abc3ed47fb8ff6239c40948cb919a232a97bc78b01994bd61b183bca5e704e4196485391ba214a91fc7d7247e0baa966c1f9259a4a1a3b5c3af0ed61fea978c10525494bbe24f80ea8f8b040c3e2527f81a6036493f52ed819a4a6c3ec52eb91aa1f5a046c10301194ba60289246a5cf07e42fa823ea5cb23143e452e3918a1dc296bc06704a64b5a970c065019a4ab40ab52df91ce1fea96ec11325b716a40f652d9809e485a96bc03d01051dee46b877aa5ab4a0c17651f18dde1cfc8f888b8a5a70424968c05701694b3e04e806703f24b04966c26325971f1c964c8d70fb14aae95587c8a58f019c96052a78f0623543bc47c58142013405a476190661d7e06687610f191d4e3e287cd0ea61d7c3b68831254d20b63c380cc8eb303343c187870ea61d643b6882d254f4a9c04352c5918a20b2961c7c5258307e411c52bf8796144420f52bd810600140a852bb80a2481a95cc8d70fd54ade027808ca56b029c959c49901d54ac695680cca5534aa406652af918a1e5a956c797255723143c352a98f1248dc0a847f18ebe1fc2953c00908354a96050927ea54723543c9528181060334940876ca543229c3d4528fa51e1f1294fc1b502a14a7646a87c48f4b235c3d2482991aa20a294dc8d70f094a6694087b68313028c0c45297824a056a94ac799114e1f2a949c15101064a463c9928f91aa1db23c7c8d70f1d48ae053922aa51b1d7c3e6528b809a023244cc8dd11314a263e680cd0ebe1e2a943c1f9046d4a161759283819a1fa4940c8d50f0549fe02a80b4a4fb07fc12248b38d7a1d963b288b2831b028c0c647f98d3a1d223b4c7690ff149ee104820b0df91c9627988590e4a1d9e3b388d0a4f315740ea85929027204c1d852778e0e1c8293ac17b03491d8e4658763102e0eba939c70d081e145a935c3110659165639f859524d6236a938c205006d1dae3b58812a4df164c38184d910f22154279526d90261fce47387f2a4d7237443b52698aca1d0a933c14f068522f645e86eea4cb1ec442ac8cd10a9498e38987488f431d9c3d0526190da21f4401486591ce219292fc53524bb1bbc43488cd1179496e28b925990a22176473885ca4ab495437e525785f60bd40755255806200cc2e75253841e0b341395251859609ca927c56b0cee0fc423b524d8cda1594225847689ab232c46688788997132c06b84d4a4971c0c26c84f0a493007c01983faa48f01ac04952458ad2490e1dd81e8a3ff0f548ff5241814e12841ea8454a47f23543f4480791aa201a91ec0d701ce079a91dc0710841023e085808ea47320bc91bc8a70f3148d6301860d0df948ce189832aa46303740718036a45f1cfc44288cd11bd081610182050df948b603884a1084148ae2518454a4531cac294522780d6044c04852258216488e0e181e4a44304ac276521f8ad211f290ec49d243707142c55219890a12f290bc10b240d21be46a886ea42b04940a252138ad212020f7c0d101be07aa0f4c1ef01a607a2908c67b0e85483e2d0920d893a134a905c30501ca07aa904c06b021a0242903c06b0121481608883b70609480e46a8846a4031c4c38c8622a3ff029c250844ea3fb169c3a1459b8b361d0a8fbc0a7079e47da8fdc49b23f301c41e68422a3ef115c24c844ea3eb1cfc1d788db11ba20528f9c227044200da8f8c8e711b147be1668274a3db081c13851eb8dfe1c8c2ea91e99192220e46e8882a3cf19ec8f2c5690e85478e2aa8534a3c31bfc3848724a3bf04d40c347278dfe1c9a8eec6ff0e161c928edc39107262f528ecc4e509ce00da5cec6611739475e33282e10d854756398830b072a0e241bb51d3840e0b2c12651d185c2199414451cf8462095a390c6ff0e41) (ReplayFast.packedGroup 6 0x6ec19d921d250e3ccc83a827f0756098c9d987d8a50f0cec0dd81f9013a019c15a837304ce1f6c3ec88c511ae1f2440492872676093c1d590b71e8243740cb83291f55487619d81f9013a019c15a921d1e6609fc13187db118a1f24943824f2587485c0289082a43b0cec0dd81f9013a0ad41b9931ea35701ac8448f550322065c8618fc502164ada8c4c67b08ed1efe0db806706764c523c5c5a1243912c60268103240d10a63df878b2292460c84f91671db241548c781b501f207e404d82530566019c8c490e702d2063c7f18429259e098c2f587db0fb2231446b87710f0a1fac041808b019a0bb4020840d096110a613e932c8843019c21084290eda17ac46a92c28843020c0208421235546260da80f903f2026c12982b300ce041496881671fc64a94986827b236a098c3ec88d70f0a1fac9c382eb231246ca968c0f903f2026c15992d104c61f6c462877125ae4cf47f1932d8652447a968c1052597028413d827d25a2447a3d4c09b25951e2e3df878b226e44c4755908920720ad41b981b70f264e543d490c30756063c7e2932d274b1f6446b937190120e8a996c09d056a099c0fa92cd8652440a3d4c09d056a04143cc87a90fbf4c348ab47a98fb2235c404878525991e6604e80a104ce09940fa827b25a2440a3cbc0a1020a02d23c9c11f036e03e40318373013a0ad43d4817f0aea455c3c98169218604149864793836e03e40318373013a0ad498a87930f321e5c46a88a7118a1db43ef87dd1016099416d933a8fbf018c04e92bd10e61f7c9b882668aeb15d40ab879b273e0e9a2bac575265a0e9a3d4c063013a1e9c3d488c5114e1e5c3ee931504ca05a40b3827b21864bc47e2478b8f7e019c15f878b067640448228e6f207e026c0db837303f2099c3ec88d70f0a20249d290652752407c9d8c3ab07454ea60db8105038a4ea49d5c3a903c94ea615f83a2a74b03e40668483270e125c83183a320ce04241d5901f26431b24632c5a909a51e2e15f80670f163a0484a9091202203e4129809d03f206ec99b9287252641d43e48167118a3e543ed92f104f6098a3c5c2bf013606dc99081b7057e02848ae903f1d724cdc12980f921964a4c08281671f9a015497880b70cf64c34632878b274707a49ccc5a50e854c360e2859f03cd31969cc874b18c61bc432b47bfa61a1efc632913722623aac8448f55056a02741b981b704fe09943ec88d70f0a20240c890c3259a455c9d183a9275d4e8e15a83a2a59b018c15a938722aa0e8c8c4c3a91d8716a40f44c6586764e9480847bfa61a4b349868c65013606dc3df913722623d5415a837304fe203c13247bf836e026c03382bf0f7e3b0c8ae90451ec20dcc0fc811f01de00ec13387db0fb2231446b87570f921e1400c823f019a0f0c20985eb090646249cec07108511efe15f81b701361efc990c37303f24c7e133880f8fb2235c40483a68f7f0afc0db809b0a5640fc75c8f57266e094c07c90cb0f16203c0db82bf01f2094c94981671f9a458c99b90cb0076019c04d917303d216a48b893870f060ca446a910b0f7e45d60f98287042d1e2e15f81b7013614ac1d4878b22e6203e0e2859f22ea162a3c5c11f057e019c0db809b074a202c40788c510e61e5c3c581570aea0332986d1492306427c8b38ed91ed60acc04d81f901f200ec13f93a304c512c625891ab235e47ec8d94c65a7563194966d0891d024254799909100ce0afc129809904fe4b32632d3ab273a026c0db93a9036e026c15f8c6522ba41141b981f9023e4b2e0bf930d04cd319615f81b718ca0ea498f825327364b2c99b90cb2642167c9d3c72b0a4d45d60338483094e12ac955916d0bea45d2990cb250aa2153427185a506d2148a98fc1b701363ae473783732676047c990817e98cb06dc632931f274e094c9cd92cb266e4ec29d9c8d710120e929d3ceb906e60e0c606531f87564e9c965811f263e4ec686593af8b3e07a298fc2bf00ce06dc04d8373263d4b2e15f8067013640fc78f8373250e09fc9658264a74f0afc0db809b04a60b6c75c8e6f06e6047c9d34c65a732318c61093ad18ca0b845d6866f05514eb634b874ca7574eac844833b20214eae04d81b7274a4ea689b913120723d5415a8373023e09fc9d3c17f04ca4c3698687a8a74b026c15f833b208a39bc81f8f1f01f20dcc0fc803b04fe099c9d1c7df274321cc3bf80aea73b42648c79395273a44fa9cfc873101d4e6e15f8067036e4cec9cd9286a73b0afc03381b70136458c826917d06e6047c98fd28702fe4c7c3e6539b8f922314405517da2fa094c76753998aa24e5e379874aa72b44fc9c9c33b209921164088844a41301449045391823605940a8538f814607249bf538d838603aa9c5c1ff04514bb69768266a3df02948f753898a6214b48f85387820212240665385809a485a3c4c78901994e0e0289216a703045424d80eaa6ff045424e80eaa6fb4a9c057534782b6007c047478780c603340318787118a1e5c9a38150a6f710bc9bcc6b709754dde04e92e0a6eb20a43b6476180c6027c3b09350916f22dc40f881d07694dce0378611084d4d261e59348a6e3001c04152aba55603329b7c2b9250d4db608a9368a6d720ac41ec8d710794da605282c501d5114e0538452a6cf041c075536580c603343c188d50eda021c0039340a6c7)) (q (ReplayFast.packedGroup 6 0xe840c788091f8a4b2413381f522060ca489f4793a1121e4c81c81c3036e0dcc08282bb03ca1e641d487dd101a0e823c3c06f0f0d15d60df8574a5ff125c998415f8562057a973c09926f94b3e0339340a557019c95552bf82024dea95bc09d25fd1d8624687608ea701a43a94261813a0982945c0fb26bd482e2449332a3c70ad499a51d1813e4d22473c2bf26b5239603492e691c7123c95f48e18222482a46fc1af27210246038809091bb043494548d980e24e0246bc1af269523560d79336919b121c9a948c581324d5a45ec2b9259d021e03180868107018c041408980c60222042c0630109022e031808a8c7f1cb431f46418e5a190231ec72d0c7918ee396863a8a771cbc29d45378e5e14da299c72f0a65175e38085d68bb31c042ec423780ce08da057c099015d098e04e826282ff026c0bf441b80d2106a220c09f088110660348418883f01a420f441d80d2107211dc067047508fe033823e8473019c11c423d80ce08f20abc06502ad054e032815282ab01940aa415180ca054221fc09f087d13d638184f489e71c0c2794267813a099a221c09f08850dde39883768a731cbc29c45358e5e14d245ac72f23c50dee398837a86f31cc41bc44f18e0613c2132c09d04c922ae1c791d08bb71c042ed45d38e02174a2eac7010ba922a603692b69147233445e4891919a2242430c8cd10c120d646688348fef23343fb479f919a1e7a442c8cd1109227646e88d88fc723743f147af91ba1eba3abc8c50ead1f0e46287c28f2323143c8487d91aa4d0a3a8c8d50ea120ee46a88a2903f235441d481d903e2072402c81f10091f9e40f87e68fab207c3ea47b5903e1ed23d1c81f0f4521ee43e887a90db21f4436486390fa218a42cc87d10b120e643e88388f6721f43d94897916a2272449c8b5112520de45a8836910f22d4443475d91ce1d72446c8e7112d21d6473888c902320444554873902221d2427c811109d209e40888268b7721cc2dd48a790e622a2438c8a710e11ef645387bc8eab235c3aa482391ae208a3e0c8d70f811cfe472873e91b7238c39f48d991b61cfa461c8d90e7d2306470873e917f237c39f46ef91861bba45cc8c10ddd21fe45f86ee8ebb22e437745bb90fe16ea00cc75d00311d6e3ad80188eaf1d5c00c47558eaa00623a8c75100314bf61b981b705760e8296bc06726dd4a7e08f8065253d4b4e24d9372a57301bc97e52538e5e4c4a928c0a524a548fe0529250a41f044c907444f814e113a05ec0a1017902e605080b8848b01bc1224451814e1142126c06f049909260378248848f01bc123424b80de092a13cc0a504f109c6052827084e702941394275814a09d28f6c0a523d909de052827682c701b40b1409580d6025205bc0a1016d02d605080b48177028405d415d80da05728efc0a323bd061e0518186830b028c0c2418b8146062a212c0710849109e0388426a45b0f5491651d3821e4aea7b0c053242d10a603791d280a310a402893ab21ce427c0c787851fc5057e91f8262819b09f488f8329231d023e036808e80a310a402880cd02be3d8484a415f856a4eac0af90891d023ccc848907504a6026413f81f904c64ae49a3415f80da4e840af52c180ce4cf4041803b06523d3294bce8d21a7064471e47e5a62a430a3ecce57032e38f23ebc1c300da4a5a066c429019a42540ad90d3031e1e147ea415b80da070c0ad801f0119033621480cd21224eac865818f0f0a3f323e4c5cb006d1e16092878380da057a3b8c3292215108e45a87e4819b014421493b300da4dc42118e8120ea03343c28f9489670ca4841409381a60154050927f016e0ca404940cd875606c412980f903f2019c04e82b5014205ac96b876d0ee2235446287830fae1eec3f680cd04c6077c99a827b04fa12cc84192d32151108e036842327621e16092815e88470ad404e81f906e6099c3ec88d70f0a1f6c46287c90ee21d5c0db8067023a063c74680f904a600f406692c10032021c24185eb0786102421190f0a7630ad404e81f906e6099c3ec88d7101206dc9d88faaa6e30ad40369089218606dc1b983ab031e3f14092815b01a64dc446b87d90f314ede07c92d6a76b11c48fe53b388524eae0e1816180da058298fc229208b19dc3a1408d820a028405b80b523ce079a028c42900a242540468f619ec2411498f819121a54c7e03681c302b5411609281971fa90146214931f00a2424482290cb011a4be60c88f568fd73d5c86581912121024e33d82a680a30ad4036809d03f2411404692f91e6641d413f82630fb2235c3f59347049e420c0288092a7533d940c890dca5f34e84036815b25f24e1a9d0c125270f4e1c0c8818f1e154e1e7a081971f554d1e15a80fd07560baa99dc2630fb2235c3f593ab05d54c7e84490452186023498ac1911ea90236026806d01194ae695c87d8a08b01b40e19346885310a4822909f250e439c25881911ed54a1e9c292871ed54b469c1911ea50f065c8d5d2d91fc5023e026808ea08b46ac84a913722ba411404d81b706e60afc0fc833b263d46ae15a84b123564a1c848903f1eae026c19d87cd22164e0c0c890ca8f9b03cc03381f3049e0a1c021823727421f32943c2b5013a07e494390111e3e0dcc13387db118a1f0c9688191203d4b4613f81f9270640bc1278043042d4a1e0fc809d056a) (q (ReplayFast.packedGroup 6 0x4d7c9f2c2a107064f9295bd2b70f9a4e1a9f7c1b7035a439a9f6d38706e622a41338f1f27d71f6c9f4d2af0f7d4d7e3e280b51d1a01549af515980a245649f3c0e503c94ade0269206a2b30bc41db8f650f8a3b3a404c6d30e85169e14f874282f342248a4913106e60aec3f28eab02f23d5407780510322065c8618fc50222169c40482fd04f61dfc1324809a1123d54028819121860edc89f45a78222452403180e50b4e1f7c0f245a7a29206dc1b982bb0136202440687a525921e2413385a7002614ac0bf47df87520edc97e83350fae4e522d3c48305924564245849722aa455c2d0921a82f3014408390890b4e430c0c78fc500aa02d4150827b016e1f9475580f7035a4c14881803f226207d40508063013645241c182bb06e609843ed92c925c64c7404284830fbe4adc08c811f02f240e403680eb028a2a840e5856b0a994ade2419131256e0f0c2029151273a18249f2c65515511f7e24182c905e64564245849722aa455c2cd84d28b4f1f947558051227e44c484483b70b4e455407d9149260a440c0fa809b05760dcc0db826725921f7a2d3c1070b4d1f7e0838063263a3a7c8aa84890fbd4f8e2b58742a7bf19cc3a14e9f820e0edc2d3c6d5060a238407485a726251f9684493df0fca4b6474f53e185fa0c1433a82aaa7bf4f6402853dd828a04a419553db878a10629ecc06b11b94f5e33782aaa7ab17ac9ce53d382ba4f46019923aa79f0f441ff53cd894e4e729e5c4a7084d4f262df8656a78f4d1425c53c5824a05729e1c4a724754f063598626a77f065c7e653bd893648ea3adc153246e1d6a989d3bb020a4c4a9ddc6cf0e8507ae2d081eaa7730a8c3a153b582124ece23780b6a7634b7c461537d90fa1e343b6883326f94eae33b8476a723081411453838a064e063958524a6fb021c0048418a6f714440ab537390fa4d3a9b8c8050ddd4dbe453868ea6bf063c72b535b9eca4d5e0cb8fdca6a709ec05c477fa6521dfc462534b9e9a0ca47b2533b81f20ac404e827f26754d261e290f0a6874b8c0435341836a4c74244859f1ff54a1e94387daa66f0f1420d533588e202e2998c81d0e7d4b4642384b8a2fb19b43a151758bca0ffa431c863117144de1e683fea12b07d401f826326aa020a0afc09d04fa07d40af4e9f9eaa065c7e2480f8226079a3f5c73f103a0ec21e9c56903d50f461e983d10df91e4e0dc887c81271cac1b5405180a20cd43c9809321291f3602792068127024c3e687eb0f9a1e4c159809300a20cd40fc8e9f0fba203489b880f213d44de3c98051066a07e415980931d3e1f6c9728237049e1f7440687cd22ea437489b918ea2eb45d48be921d8322439a8bed2fd07564e1c19490b6a2eb3d047b5913787564bf274fc263226e09fc79947cd8f263a7c3e6824f04a6442c9c18eb88f9b01443c98e9f2122024c7ab87cd066a45f475c917522c5460e08984cca2eb48748c1803b0f8e1f048ba521d85660cd411b81f32307442c0cb83291f9945f68be9383221545f607982b303e60a1c11b929d0fd20bac1d492248f9b459c04d833506ae40fc3e68eb904a60cd407982b3036e026c08f87cd1d724a4c0b38fcd00764c541afc067046e1f2c94692370eea4bdc0ab8483010e006420583c306bd1f3615993830f9a442a74fc7930566024c028833503f2460c74f8f3304fe098c3ed92e5046e093c129908327063a0274fc1f9056644dc3ed87dd25ca203411b824f04a63a7c9688ed89d3f094c12792fd0752489474f917d06521f628c1c79303f20acc0498051066a460c84f8f33202209fc90e82631d021f6c1299287a5ca4b5a8c1c1f9056644dc3ed87dd25ca203411b825323064a1c76c518385660dcc0db83a6a26f099c131837304fe3daa049c79300a2024c89b515d82d24a7a89bc335212b460c84a81b722ba03361b982bb03f21e62049c4b10f260144066909122ce3ae40db80932196063c7e6833522ce094c1599163226e08dc98ac1f30ee144de1d587cb101a0e92049c2b304a603e404981c3020a459c0db809b00ce0cd40468fcd023a44dc0f9910b22c64cc498a92aaa663015c0e1810501f24cc497b878d0fe2213c99a92d505de09ec1d480b903da4ed42c684bd22e14cd62f586b326671cac315533183864c5698a836303d94c562cf85a922e612248b8531389a64ed42675137838602347e6803d01f2094c1598067046e1f1c946877525ee120c0438755078610141afd23b22d9023602a808c8127459c0db833506ae40fc94981671f9a0154049808c819b1e4c15984b100a20cd40fc835f226e3b6484f90e704a6063c96b8fe30f8e4b240668262a26f07e41598335226e094c7468e8107560dcc97e92cb84ce4b24404513783f20acc19a92d70f8e1f2c964880d04ce0dcc407d075075606c41d2435f83f20acc19a810506be3b6412992d70f8e4b24965826286bf0cd41af81c3101e093c1298e9f00ae0232407c10503f20acc96b87c72592099c131837304f609f4841805701690d7e0fc82b306be094c7408373036e1e66407826686bf07e415992d70f8e4a34964826704c60dcc13d8e8120224bc407c81bb257a059c7ca435786ae1bd41af479380a20cd48449149226244dc1b982bb036e1e4c7aa827f101e09923c9d089229206dc89882bb06e644dc028833509623aac3c990c30756) (ReplayFast.packedGroup 6 0x7e49d493be902707e489193bf270a3dac4098f1ea77f07e476c8e6f10270dcc3df881304cd4ea67b287c504f6098c3ed918f27d24132960ce57031e3a3284ac69f0e8d05de0bb916302ee05e484a805125820944885832922164c147ab93bf21214b068489167036e0afc9ae903f25823d5c9cdc19121964cfe0889122a583459c15f9091036e4d74960903ea58707cc99e928fa51e08da960c107260a448c88590cb03e600fc99e818f0ede3f343e08055016a09ec10b521d832e06447e692d92195428e188832aa12b01440bb8eb92107043404a4f6f8cde19a41834417822a4cfa202c48910f90e7e982911882ef105c0bc82b903f201440bb909f212a10140d581b1037e06ec83a90ab202204447b7876d25d6099c1318397073e09ec84c83b705fa2a0c16483510e913dbe0888f3300764cf4042908321320edc0f590a2880b105c0bb805102f2425484f84051edd428e854842f08624294851872b079a017c2f283ff0c5a0ff427f86d108f93dbe7b7909904a2420c194907525863cca202d09f1ede426412890831e6600ec15c81f9013a019c08883b706521014042876d25d621f4131827b060e1b5436590a9091642b2202d09902223ccc01d8f95243a0ae40fc809d00ce0cec08d81510f2a1e6c91b8755251a1e241e18405047e120c9ea90a49edf3ccc01d82b903f23dbc041826704c61db4141929d21064b5c1ca9099258241d40cd939aa5830edc52b5095a13e425499693a90eda4cf496053a9857207e494e92eb25ae0e7c1335095a65a42529cdc3291f29425608382b9013a019c9829083212a4cf413d876d017602d494e887d00464b1c2f5939b215211c49f8539b8906121c9ce90a4a65b0944960d305210548768919010a23f0cd40b04177882e05e40288177020e04449cd93ef057207e41b982671ede09447a6417780a205dc0d581b703724fbc8c791b5076e10462cf81ec82ef105c0bc817704a20144208921d223e50148c7521d80a205e420b817704a2104490e8f4da70e3d3419493a89e9b3d340c890b6a43b05e415c81f906e6099c3ed92af0f7e1f744068051082e05dc1288411224a487491187d6a43b09448178329209944967b8935b2247070c2094f719e3e065c7c04411a5260ae40fc837304ce1f6c95787bf08223dc498290b7031e3edc0928055016a02dc0a282a127c53dc60e193052232104e1db81e488234c148174177882e05e415c81f900a210440db84131ed600ec0bb4413836e4fbc15c81f927fe4bc47f1803d02ef020c3b692eb02ee099a208c05102f2105c20882b903f2104c7b7826706e63dac01d80830eda4a7496b8335032e3f8c3eb921c9edf0ae404e80670fb64b2497192e5263a020c04592c70906010401d840d0bd63dbc8fc8f70882701440bc84170822448c8c7912305724ffc20990e7224a051c168818f1fc6295c960932ca6af19b432b52c1857207e484a933d05021db494e92eb25ae4b1c133870f06ea0d0c210d26d075d104e03682b903f2027403392f11fc6047401e80830eda4a7443e8751258e120c1e18413084246ba892d357224a4b049cdd21d1ed54b0615c81f906e6099c9c387db25c6020c01d92c11ec9449615c912321ce063ca008fe2a2470ae40fc809d00ce0dcc13387db25924c1497192e5263a4cf4041808b258e120c020840d0bd6448c8fc9124a6af0ea41db9403231e4e6c19a8f650fae4d5aa01c3b7260a463c15c81f906e6099c88c87db25c64cf2208c2b903f2104482a837304ce1f6c971933d010640bc01d9402a5274c1488f441185724adc949833b231e047c208911f260a50167b5819706523f8a208c2b925260cec0fc809d00ce00fc99e876d25464a7443e875102a64b1c24183c3082217ac9ce91aea8074c1478f5401a54a4ffe13d829d212a447a9fec6a90e8d4fee24b8489215a1b3485453f983363cca9fbc10d0f994fd69da87429207240c98e53f3803a481a9f6c669252f1a5c32a5225a70a3c7a481c2fd259209ec131441780a2105c086810702224a5c740441782f20144481909f1d02489483a93d91e66105c808819b11523e5220bd3d91e66489483a84172587066c7ca441786764f64799922520ea06c402792c3057207e404e80670506098c3ed92c9255e4b9498e8155047e105c04890a4a58748248415225a70a3ccc9619011244a4d7e1db9098a5870cec0dd92c325b23e52961c2b903f2046c0a887952592098c14192c2920705e402889030fb202a415c81f903224e1c74690e706e6099c3ed92af0f7e22a480f5223866a0e9a8d5c2c90d960c023ecc0a9057207e40cb91591db21f641b982670fb61f74957880d0f7e1f7c9118e6ea2b346ac15c81f906e6099c3ed87dd255e20343df9159244a0edc3ef8fdca2b34b647c0490380a205e415c81f9013a019c8ac890327de4fb476c8e3d1d1a0dcc050935f031e099c1508e570fb64b2402a92af263a02dc3df84831cde01b407581cb1dde122477693f188de1d0a9f6c2b903f24f649f68f6aa71b0dcc1d14903a2b205e415c81f9013a019c4818ed91c7a0dcc0db80a104ce1f6c96492af263a1efc2418e6f00da4e32481c179057207e404e806700d64e147b58373036e099c3ed92c9255e4c743df84831e3e070c075838312054ade0db81b520a9456602882c922b24adc76c8e3d06e6)))) (q (q (ReplayFast.packedGroup 6 0x4152431c2b903f238f23d4c2b903f23aac48182b903f2019c3d480e5082d1ea69f78863017e120c1b981150fbe01b4761816b032e3d043d480a121f203ac24b82c921f53b0e9f78863017e120c1b987df0f524f4c7e247a98b3a4c9c2c581190a561ea2481c06703f21f7c9f78863017e3b0c0e5890302d643dc24490f89d87120c3ef806d1d8605ac0cb90f71e82122c050810721f60b240754ec389061f7c0368ff91206122c7fe9327059200ac9b393a09d570ea49f788631c7b0dcc9d2826692073dc47fc48639fc605ac87347df8fbe407c0b58f808fbf059c0b48faa8be705dc02887df10c642a49af8fdd0222039407381c3038a427c80890ab0be64fec6324863a13e4d7c7ee811101ca071485584890be6070c80845f3857207e4033809d0376240a2f6c1bf0d2617d42f685f30af615f426e88630a351f7e028808902ee05e471e87df1d860144044817702f23aac71e4fb78d8e0c0a755c7df02220ae40fc8067013a3f7407281ab038607147db91b31d5646d27dbc2b903f2019c1b980bf04ce1f744068fb721130cec1d3504da0c6122c83347df857207e41db87df231d40e61db811125e20154150829d016e4f8c9ee4e3d9c7a3bc40e18111231e07940adc15b26b538f63df8e3c9f8b3f8c7fd8ff1036e124c05f4ef19f8a413271ece3d26b638f48c7811102b64c147784fdd822207920adc1f905720dcc13387dd101a06dc1d483a1066a056c9c94fc582ce3f727b8c4891ff538f608882b903f2019c71e8fc5076e04441b98267259240e48918f70a07302740b38ff9268207a271ec3b7022238f49838ef11f8b3f8c0b3912320a93bc615c81f900ce0dcc0db80bf04ce1f6c9728ef103ca070c0e28fb7a0c612248324ef182ce0cec7db825125ad38f608893e682f305dc044805102f238f47408e8d1de24b027b5c6cd06013bc67408ed91f8a0ae40d681f900ce0dcc05f8f6b04ce39bc3ee880d21a60ae4092903900da120c08a80a101d6072c77784971de21b3499783a2a073039491181629f8b3bb476c81ad03f2019c05f84891dde3dac7378f6f824a4c9a7b5c1f905720dcc13387dd101a0cec0e992fc9c7b01449fb8e3d20ea3e549ec93f89c7b12c49c3417980a238f40bc4575823e0cec2ba87a89c7b38f43df8ece9c7b044404a417980a204440bb82b903f2019c71e92d91d023bb40bc81e51db21f7e1b992cb0fbd38f602881771c7a3b3c02881771c7a426402881771c7a12c49ad4e3d9ed638f47404f6b876e1f9408881f900ce38f40bc81e49d57122448141798356071476c81791ddd38f6088938524120edc0f280e527c11f9677690a91ff24e140cb8f7482ef022402890890fca3aac0318177218603dc0b58169227e3f1481c8125264e45248ab8e3d0906124c8a8878324763d561a5835107b30f647a6c3d70df938f686181ad017e07d488193051e9905de3f28eab011201440bb80fb01de45547aa8e3d1f8a3a7e978805505424fd271ec11102ce44fc81c83b703864b6a0bbd13f00a205dc8aa87bf876e3b0a0bbc7e51d560144044908900c605dc7e283b70222452496681b703ea02fc24481e5038a455a0bcc489017d05de0888167227e448c81c40bf813a0aec1b992ec811f15a423b408980a205e40bb80ed018602240478eb901ee03ec07790cb22e23d5c84880bf073f4c1488540bf84a207cc8b380bf207e0e7c8b140bf86761efc94a8236811f4cd40bb408982ee0304076817900a2023c07b80fb01de022483a90a91e6602fc7ca87d780aa38f49fa40bfa65a427c05f901121320e7e0e183b727fd02fe19d811b25ae4a540a8408982ee023c07780f7018603b40bc805101123d0405f8f6b03f20dcc13387db255e4b943df8f1f0fae0cd496b8251269502fe7b581f906e6099c3ed92af0f7e4492044c177011e03ec07b817900a202241cf8251017e4bc414e91191d3e44a21cfc08902ee023c07d80f702f2030c028839f21ce0dcc7b7439f83f24bc413d82a104c61f6c95792e525ae0cd43eb839f21e24e548c750f1876e40be8fe81e8873f46cc3df9062817f4c1485b408982ee023c07d80f702f207e405f80c300ce01441cf90e71f5643dc1b9811d007a099c3ed92e325ca1d5c98283c3216e094404492c7081217ac9f290f0873f023c0bc8177018603b402893d504a20e7c94981f906e6099c3ed92af0f7e4c14891902ea7ab05dc04780fb017e030c076817900a24f549f48fdd023a00f48c781f900ce0dcc13387db25c64b943ab8089258e0f0c20485eb27ca46729ffc1ed23fa0a843698306a50f07e41b9815b04ce0cd494353e981da030c07d8e9f27a94f9624d939ca7ab07e48d9837304ce1f6c95787bf20c6448c8d2408f82ee023c9dfce81266b03b404a4e3d85424cd2409c81301e203fc7ba48139e8203d487b408f82ee01440478813277e4fdc71e80f11d194efe409808f02f205dc06180ed00a24f6474680ff1dda07e476c837304ce1f7440693bf024a4ea497e83a90daa105c18382c927c94ea619a87829edf0e0c52a4813811e01440bc8177018603b44098f6f22b34b647674f6f818603b49fb83b71db238f49df837301ea070c77681ed070647f47b78aa8902704e4054915910263b3a047c17902ee030c0768051011e1f669c393d92581023e3ec881327523d940478ecea753) (q (ReplayFast.packedGroup 6 0x3a344ff41a79e9a0a3439c8ef10136027c3a5856f034e3d543d641a78e721cec04d8099034e075448d4803a5be1eb229bc26b0ca50a3614685370db7154c3a14537851a1d0c778809b013e1b6c44f886d1006287c29b856f0e951b6e36d8a3b1de2027c04e863f1ed719f43a44f4d851a1d0a3d8c7b10f6a232c4d1c73f0dbe1c8236dc28d0e863bc436d89a30e9615bc7b58f4d0136027c397853710da236c38189ef0ad627fa7b5c39312ce3d961358f5786260dfa36dc38d0db51b7617c86d68db71cc4778809b013e027436d837b0dba1d2c461856f1eab219429b8f4d943e200e2b289ee8db7026c04f8803100a21b439f87030db627fc29c8563143d0a361468a410ce627ba7a0c20104e50a3632d828d13de19b433b8a3b114228ba799c66f12ce0e2c4d183130e9219141bf48a1813e0274755428d8d660a34778889713de196c33d866d0cee259c51d8a2f0e5a1c04460838b13460c4c3a5874906fe0b3425586b0851b196c04f8099013a1cf44f7867b0cda19dc4b38a3b145e16c432088a10fce0a3410a89469de3027c04e87050e26290c778865b13de19b433b8a3b145e16c43208f1f8e42232c44d4ef194221c4c521870501363bc450f92531dda21a2778ca110e86154c2b189ff09b21c84464885309e604f448d4eed91961c8276cc49d099203aa75cc09f013a19c43348a2f14763aae2d886409d1b136c29c4e8180ce20c4962928d1cdf20b400782389c7b027c248887c9bff028408280ea9bfb15942a74903879a48ea43fc5fb112621fa46ec059016d218e1b983a69027114c22a83cf242507ae08981ea8fcb106c9ba80868fbf019428888e32472055a3edd2a30ef11f6615a83ab07411f5e2e286508f7f0ad41d592f7273e0e82066c0f301991ea6020842d08361e669ba80848ee315842b48187003e02da026c04d016d17ce05185830b0203ac2f6c025030d15d60e3812d030912ce33d847e882715148ef439f82660c4c0c2435f821a0d2e029920683b706ec19d8150839b17941fe4179824e05de0e0818482b708a418a832c823b03d4066c045015d022633593c880eb06140c481350a910146028808900ea44c40668eb9023a432c0b5816922c63f3481f817921224be4092932722e6459c15f80f7212206b404d806702ee45c41a5916d092621f43b6815b010e00fc1cf415b885a056a0bbc125264e45cc07b84890b1e1e3442784b90862056e9c1916a823b458c0668eb9076e04740bb815b02f309443b8417781f603bc8b881db1ead056e08e80cd1d7242440bb8f5702b64e6c81f415b819a3ae4848811d02ee3d5c01d809b036a047c98a9167057e056a0bbc11101364bc414e912322ce442c81f92b7057e07cc01f811f02b70cec1af411d819a3ae47e68167267e40fa066d091019a432c03588dd25f103368489385243a3d5a03ac08900a205dc06680ed02f201ec07b80fb00ea03bc0ad90f71e82437415c81f900ce1f5c83a87df1f56439c08e809d06e6099c3ed93050f861d5c85b821704f602d400f805906964d24875415b839a1efc84c87bf02b63a7c7b241dba5e20a84817415b8f7e3bc40e1918f02b64b6a0e6cf75234a0edc0e6906302ce3fe497882a12745073685482b9250e46ca0bcc0cd00a205e40e68e8120ea01ac07888dd1e6507360bc80cd02ee022402887d901820ae40fc93f71d1a076c71e8ed882f307340bc9158839b05e484c8179039a3b3c913804d26b507360668179096605e42588ece82f303349df8051019a03b489181790f7e01420bcc0cd00a205e40e780ff10264f64776417982f203340bb805101824fdc2ba8e6e82f3033402881cd019a05dc02881791d9e12c425941798fca03d406080ed076e104c0bc80e50aea48249c293e08aeb0ae40fc8ed906e60cec3cc44b3a34a03d47b24413a44a39ba0e6ce8d27b2204a0bcc0ed082503360bb82b903f2019c04e808900a205e42f980cd20ea05ac0b490991f2a40440929327213e42ac0d881cd21524f14072834b214a124c97b928d2652098c13d93a9022a0ae44728f6b21590d2e3c18f552779073684c816b1f2a05a4808909f0362049499390ab1bfe37f415c81f900ce0274244858f25ee21f43c4928d2652229c423887104ce098c1b8827b0bda42b416481cd01a63f120e6c12502c60cd496b825109650336028808902ee05e42f98eab0f520ae40fc8067013a4fbc431857501ca039c0e68125019a463c8da834b25ee4ca4131827b0c270454995434b892e124c8db91af0f06109c9de83510696184c7a640cd9d561ea42ba81cd024a4fbc0664575a78a4fbc0fc8067120602fc2ba816920ca125c249906720ba0b2446c80a103223c7a2bac373057207e4033809d203e15d487c48638be60144044817702f2218c3d447c98b9a1f22431cf6f10c53dc6295858a9d571ea415c81f900ce02749f78f7101ca034c7558125039603348d990e7236a12242c792f710fa4a34994884704c609ec7e2cfc527524b5a7e2c08106021acc25f40cda75203327c0cf810912124c8e24f81a39a121c8e34eab8f523dc49f782b903f2019c4818373017e099c3ee880d1d5605a48268f8101a603949914f8187520e8a30ac6130c2a1bf27b8d3c510c53b0e21784b890c7240c9f7886303a63aae0fc82b906e6099c3ee880d2112407a481d0e702d2) (ReplayFast.packedGroup 6 0xda4492838b0e621d0c32d8fa514423cdc2ac825f1f3e262c812c70b201b1bfc3914f9f82f609ec06d80cf014e0074052802d011219a43368229060239f449c821513d928863a18fa51f3e3e2c510825f1e6d3e7e3a1866d13d23e2e05380a30b02153279bc0a51f163cdc0c881971f3d3cde7c580a1014a3bfc0c78f369e8f02840528f47032242ba7d2cf2514360ca47d29005201a24e44f4817b042a39f2806c27b019e036c804c6d10601401613d80cf1f4a036c1df83010ce227b27d2c27b01b6033c3398f7986020efa7bbc0a7003a02940168fa49cef029c05286610cce4a4a72fd107204a0cec87e4a1b814e028c2b18e76935b3ddc77a81911ef1264e3889266922b24548018a0c924b471c4d68e5f02f6288c492856513ed24964d691c71cbe05ec5118993014e028c2a6854f143615bc26b84e3140a2494801c55f0e22053c09e851924b213ca792c02b003a0512791c4db09e539f605080a501463c8c83d827f20f939de271854e9cbf029c00e80a5005a028c73b827b1cbe39f411480891496097c8474e7d9cbe39dc06d802d048a254c067801d0146481c84080a7014a028c10a8a390112292c12f8e7904a2421272fce771326036c06780a7003a029401680a31e4a09144a99003042a28e404492071496397c12f90849cef0e344c9830b12da39dc73e5003a0f20cec8014e7792da264c06d80cf01420074052802d0146249479282a5076e481c12289531cbe41a473b81692009397e19d8e5f04a2400a792c0db005a09144c980a101460ca480483b71e273c9419d8f772002066c789500992a6033c00e9207124a028c50d814f200a397c12990089cfb033c050801d014a028c1bc87ff110a249473e82a9054a196c33c866f042628e479d8a4a9cfb0edc806920720de05a473e52cb8076020a7c4c6010df93c9605080a320d23e240cd8f24a58323043b286ba9bf71cc405280a306f637ec9d852b78cde1d0a958c67505512006330825f06f618f444b8800916722cc4604f8b814202940518f2720d6066c7c552ad912e18f294bc22505551b0646087650d814a4e4f8808913d94a1e0bd8a20a31f029c05292969f4b022432b82290df20cc24b5c96b149219944b4496b8cba19844b54f3b8b6217521bbc73106ed3cb605080a31e763cb21a1c70b06853cee8c78fa5032e3cea937c7fd0fe93cb6796906ea4730284051906d1e56066c7c6434386861c84913c76911a5487605380a50cc2199c90e898aa44b134c23e52238076021498b88c4a43b02244c251cd8ece13ca8e3c02b01b2058a79ac19b031e3cd28dbc7651181190632088bea36b3a3427851b38d2e1b5a8d7c6ff0e4223247c7c883113a1b942ea4f2d9f1e066c796518f831e064478251738596081c1235171a52205428b6c11122d607fc16382290c360c028b5c2c722b11bae37086eb0a2d0dde330825f11864b7c1bb420f841a083c37e5167813a0ac497b515983fe091a8abc06703e61d428aac111076e0bf28a4c491079617d420f5131813e123c43e5129857e06fc416421784a207cc10b5125820e0a4c05c51238c5e09ca885c56908c21d0a881c11121f7071407550f98952109a87bc6d50936133a878c2c5052243ae1008270a1cf0edc8c050638066418c8ec8144a1bb198c7fe50d380be4f3a865c6ff23ba0e3c97d50c3871e0b848fa50b78d7a42b63b288ce8f331e6420c50ab8cb219b4227434782260414786433f867e1b8c1a350a990221f82852c87b11b5427e31b868ea1331acc34850918236047c77b50898eaa1dba83ac0652559419e9aa9310a0cb017c01b50638b8e415638e86fca09b17a433b8679017940fe15881f504fa098a817c6b705dd407e0e3812d02c510062508400860f06bc958815485ff0c1c06a82fea0230c641bf4c838722320a39ec73d24dd3ff62d785d49fc713642794fcd84a24b3a7e2c5670e853eae09381849f2b1ebc43b4f7586ca0d6a7a6c36907813cce334874288030f549ce43f987f2008c2004ef1821202e275cc6f90bd13a3642c88da948715542c94a4190a6220c2e986eb09e128ee2718506945f08941984a2986260cc250fc311065d28461f885e893df16fc32849678aca112c2a448a18f66236a39dc85911a21c82320c85509e518fe46487208a73170c2e080368847138c2a4428d8ac21d0a0d3c1a70e86108c39d828d10d6225c43488cb0a7228bc4508a3b1e9a3cca29cc4230e7618fc146886b112e21a4465809f013a19ac51d86410dc23bc43a44423834e14e4520828d10d6225c5088a3b0cba228451787430cf2108c4b341a7834e28a42b489ee8c7f14e4520828d10d6225c33e863f147628464f781a71452251e2b4917c88470a3443584230132027414582df128d18fe04f809d0cba18fa29cc1a714520a3443588970a7247944f7489f8aae3a323d6c6a101d514ee98183b08a73196c75c428d834e28a429d828d0a721eb48be89ee8a77026c04f856f0b02287c50884dd0a751eb651d89ef0e721d2c38287130f5a290a29cc1a714520a3429c8a1f113e27ba7aac66b0e853d363828ef18e261c84521489f834e28a42c08ef10a92246c3a587050e26227c5214ef1834e28a44ffc581272d246e32d8742913f112c51d87ad9e3e22848228a2e8a73026c04f853909ba2842146c09b013e154c2b08567143e))) (q (ReplayFast.packedGroup 6 0x1984185838b13f637ea4fac38b0cc227d24b5c8fb144a25ac515917d13d525ae512896b140226b44f149fb82f627a67c589fa92d718cc512838b0e62157c4f489f10e161bfc4f6896b0e4527a63198a250abe1c2c1c586ff0e6226b44f4865b0e4527a605380a50146195c37b854f13d126b605380a501120284017801d0cda26b251ec67d0e9928d6334918e944b18cc47d8a250ac215a451a830b04be19842a9838b20de37ea51ac63311f628942b485610aa61d044f4c30b07161cc44f8870b0dfe029c05286570b5a39dc4f191f109b627a2512c5530e820c2c385838b0dfe1cc405380a513fa27ac2b28a1d09b605ec5188a2b0112195c51285ad0cce47c2518c30b071619847d24a1390b213c24cfc71f0a452616338874292d316bc2fc48fb8aba18cc1c586ff0e620aa447d89690e161c84464889d0cb619943308667146a463c51849698aba1bfc90e8965913a232439349618b8a1a8c32c48fb8aba23ec05380a501120e2c37f873112c248744c588c3113a097c44688c90e421b843828f6b0c79258606d802d048a029c052808907161bfc39880a323ba232444e865b0cc225ac30d8743147a284c118908691f715741c586ff0e6223ec44e88c923ba24aa47dc0a7014a0224330894a8c670aa44aa88fb0c65249605380a30272063c19685930df615bc2a8463392c2157c1c6830b0e161cc431946359f463e340c88f028c671bfc05380a50e42232444e865b12be249445d85ad0cae25a4319863522c5249605380a309ae136c6fe896491f7255415491c71436259405188fb02f6402c0a7896286eb079c0ea906c8553471c1b4892506ea267c1548955130a0e343858731123638d44b08a1b12ca15648064e35871a27d62af870b0e6240324f6c6731f3d26b61ff847e930b1c2c4c289610ad6257a4c2c5530e7623ec09e8fe312c50aa605080a505520b444d689ed13ea1cc44c28663071a38d42af855912f2286c4bf4e358dfe403444e8705115e3dac35e49ed8552036c0168245076e1c2c39886ff1c6a196c33d838d13da3c9450d87230ab227a271ac0a1014a0aac19489ec9443028405289f58cf24a5a4d6c0db005a091473e898f076e27b405080a5065226b415549ed9e6e3cb41b98a20935b39f433d89f48553028405282a9054a196c33d866f0cf2084c4d6870b12ed26b639088c9110627c479d89ec933f0da4492896f0e1618fc1ba8957133e471c1b4892512de1c2c06d80a1014a00b40518883048a24b439088cf0fa61d9471a82131cf20aa416883b704ae3cb4510833b135a063c0cb8f149cfb028405282f9256139e632d866f0cf226a479d89a09c6b029c05080a5054a0aac16883b705f2196c3378f37144226ac4d493870c6e1af24cfc37512ae02840528329055619ec4cc499d8e820aa21bac369124a0dd44b78e35125a1c2c37f80a7014a0e4c4ce899f0aba4774464889d0e5a26a404489a1042a46ba71ac0a7014a198433389a9011226824cec70b1c6a267472fc5611f1538d671a87430ad2266271ac5590e5e0e4c4a0c65b201924fe248893b8d2224e645392f686eb471c1ba893b1c6a24fc79b8f250ad624e249fc01d076e485c49f817b1cbe250271ac0d9019e38d41948e951e6e0edc0f3893f0ac215a48374e359c6a036c016824504f6007405280a320f643f473c8e7d220939e605180a520f6036c8aa8f469c6b036c016824504f602840528e791d2a38d47508f4f04aa44b48aa8191217538d606d80a1014a09447588e3522aa06447424e95819e4fca73cc0cf003a0294051908504a2481c73c4e7d84a63a5490b8f469cbf036406785630ac23c940f38f3692770dd43a091c701b600b4122827b019e029c052825f1276455472f91ab0ca9397e4c58a1314423c942b589f0944302840518f131e5924ee1ba893b077d284e943856513e124ee12f874104f6036406780a112760dcc5108f4b06523ddc943856103cd24ee3a0827b01b2033c7948e7d06523ddc0f3856913e10dd68e3827b003a0dd41db9217127624fc12f8f29142639f249fc0db005a091405280a3200e4214845908f1cf20cec7c3493b803a485c1db80db005a09140528f5b1ef2397c49d8eb11d420954896493b814e028c49588f702f625042a7854d143624fc26b856f200624ea758c251049e3ac272fc0db005a091405290fd220a397c74a8f8784a624aa7bcc743003a00b413d85e304513d6e1db827b0142097c1b98a2114263d2a510c28304fa3d6a509c0a7003a02940168229263e02244f84375a38e0da44928a211f0e0dd48348f8706ea0e2c398827b14263de44b58f3702f63c9450d8a1d12fe15748124f799f0e0dd43a18673200a3d1c10a8938942709ec06d80cf14250dd613d80db019e0dd4509cf331ef10dd613d825f06e60dd45099000a0df05ec4f45001814e028c943854f14361bec79283309427029c00e80a5005a08a4044891f13160d0c0a78a129f0f09ec06780a7003a029401680a320de097c83c8f291cfa08a41948089240e247c51581d520023e1c0b38e74a0f309ec06d80cf06021d0c339866913e141be06d802d048a09ec06780a1014a028c7939007210a41a483d828721160c043a1908f0ce60cec4bb506986523cda794c0a101460a0c13e8f289e973d2c13f910e9f4b097c6fd4f9f814e0284261847c9443) (q (ReplayFast.packedGroup 6 0x437a658c07100d63b34129917a9223038c068891098bf01bc036835697f71dcc417842f0832002404247d983621f62527c2b3259d292e3a98238948b49b41d842118dee1bec1084a4184f228e618c8380946b071c0ae4a3183e628b61608238944b12e4511d3431095014e0299246943b209441f4a0da4624e72504c4a92739281630891589403039c06b81ec93fb0b2c1038295247e19a418049fb88c627d61e7844e93e31c6c3a449ed856e03cc41649eba4f609124f3c4410d1a229c42149e38a5e05fa1d3c1bf05860e9a4f0c1b5023e055a49cc54723fd0ba615c823e85c706ec0ab42dd80d217d404f863703f20b749678239117a1f3c17188110d190b7616e82630fc24b24408931d05d21a3216ec2df05ba24e434649ad8a761c9a400c4a50c920f7422846e18e121c143708db10dc716043a546e18e121b8438286e30e161c1c4d68cf91b6e285c50a8c5f0e961d242c285830cfa1abc35180eb100232c418c852b142e28541bf89e11af521ae44b886a93c303ac26289e304e602c433d89e093c700c4121815d06c120066dd83891af6278c33d8bfb02f620024f1c4c51b7614ac0bd880117f602c44f0c813243d26b662f8db712ee16143a486af0b06285c50a80eb03c64bd24d5c06f048e00b407549a59192220c2e949a18ab21cbc185817b24bd263e34e89838e321d1a4bfc04f248d25f61f189798b62174a4bbc71b0e9525be1f18a4092db112c23f496b862e050419849578cfe16d431d495382720cca4a3d19b1daa10b48d1493f9d4a44ec216913c91e323c4028492591161f5412b48f19cfa2884313477fa25e44fc31b91448ddb221445840978efe4c42028c051012e26ac154896f12ae471c06d80cf005a24b416f8245060215368209133067645da055c6ff0aba1c8a04bc2a900a2255c4b791c701b6033c050801d005a091449680ab045e08c44d292070c36268411482151d323d240779029014641fc0539119134a1acc4788097036a1a7449f911c8157255c05380a1003a0294016912f1ea209fc141913321fe1b4436a82290bca11ec4cc405180a202ac1548713077a0c3e2cf874a815b157c09e8fe28157014405680ab13ee15a41878f8b14450c3e4b689e9149e19941c5830b02f615644a38fa5149501460558051015a0c2c18789f7145a15ac2a6917d1495153650d8a230aaa25b4330825f1436288c1c5817b1bf50c3e055805112da0e2c51680ad06161cc41548a050e06156c3768953061e293c33289251496293c51680dd019e134c052854d096a27824b1c70f0b6a47c2492c0a7014a19b432b85ad0b8a47c43878a44861f02ac0288a050dda28b42ad896d015a0aa405380a10ce60c3c23e8565144605ec5188924861f19cc18747f98e321fe24a9c0a70146135c26d8dfd14450c3e4b680db014e029401686c90caa292c12f8245014a254c187861b148a08c4897430f92a62784502896d005e0074052802d14720ffc1874925946a292a47dc6f906551bb6055805113ed153612f9164850b0204765405180a20a14154854d14361bb22a6c051050a0aa42a686ed81ba03640518a090b1624922a6c9e706eb15943764051850a029c051856f00a215342b289e680a30a141548963141223ec05380a3014a014429780d9019e028c50683751219258e06c80cf014a028c5048963141a24340f3825f02f60754835495f8d8a1d1a142c713050924960bd909c850b0a1406e80d9122b162c3a549118d92134a47dc0db087b00b41224285815a0aa405380a3143610f42a6854f0ade135c37d86ed12be1bb44f186ed1cee0e2c39889150ab60a12376c0dd019e029c050802f003a1bb41ff847908fe23b636784d28ddb037406780a7014219dc3109224887b159421e89ea8d070c041e0443d8aca02b44af82a90e220c2c21e42858e063a34142443d8aca39dc1c585530e82286c39880a7014a278c38184d911b647c442c85ad1fc6195c398838b0aa61c0c2b28e7711b621ec4f8825f124a37ea142d2f31fc502b639882a9014e028c4aa838b243a02b44c1828512fe286c4bc87030ab6236c42c897d087a3f8c2b781390aa218ce37d832c887b1cc490e838b0ab61c0c46d885909b20c340e784f30272063c91c430f84520f8c10a9108861b42942c9428582f6260c2aa852b12aa48741c5873101ba0364051858b12fa494c2b8886d1c02236a056c2a9015a0a142b48976850b05ec488895481570aa48e3863311f60a144c1896b015602b672f897e815725e42af921d07161bfc398817b09b6230c432888d113e14d44bb848f02f625e42af921d11da0e2c0508097014a028c4f48569131e26b44c5825f087a3c9c8038dfb015602b40de86ed061e0c3431e87550d064c724f4c56913d925ae50d856712fe05ec488c0a50146423412f898b22fa25da142d1c7055218cc47d896b143624441428fc514390a1637f80db0142029401680a30ab205ec185838b0e624234795900b050a1cfc40283790676091484349118c66471c154830b07161bfc39880a1003a028c32d89110ab205ec39f8dfb1e56402c402827f05060de4849907f06760ef48b690869223471c15488fb12d6286c06e802f003a28744f489110b5228244e5923b242e053c8258e69085e413a4f4c2a9077925ae31988fb144a25ac4fa89fd13f615644f449fb84be) (ReplayFast.packedGroup 6 0x250a6ecc42d085e37647f54e45922602044a14dd98052006c0138dd91f7241f42f28ddb845213fc90883fc9bb301bc7e38251128517de090842d085e463c03685f70b3a3f7c395859f1f5a03dc7588ded1bde01bc7e38fdf00da3e0c030890b11d2248c207850d0a2a102c39088c703f617bc15f8fe48bef01bc0368fff1f923e147f685a90b463ebc78a80f71bb2115c2fb8ffb1f3212341e585ed0a56152421f84f9107e41f4971933d1f75376607180d10052006c26783fd0c3624622fbc46d03223c3a090c06b1cb6463c73a806b00de392c0368e431c9e038c030859f1c8e06bc2ce8e59141e121c21580ff0e560484207850d0a2a17dc51b85ef0132027c04d8e2b1cae39142a389fa946f01ac0378e4b057e39422f7c1af0f124bdc3de928d0bdd17de0358e4f0e56376c0378e4b1bb207cc0fe81fb1c92220446385e50bae1c8451b45ef835e08fc19a814f06d60ea40ef41fb83fa07ec3ae412180d6376c0378e4b00da390c6ec806111e628648e382bf067620b497092c5002a0484091841f0bee17bc8d751c780d639428d7c7210eba231a8d3c82f258a48dc416800d02a5463e2c68e74a2ef229c34851758b62197c2ea51638e4e248a8aac0250036051241cc83911a144b688c8742a23b18b431585bd0bd1446607080d10da218b433c830082930acc030931d25ee293c3aa928d0bee17bc0908123046e1d740a488c70e42248a887c0e301a24412884c0df01a2079c87651078a5214049dd5105a776134a87ec83d0f8d42ee2d785d2a15f0afc9ae4fefa7c614a27f4c4cd11da3a827e5c45d1e113cde9088228926f094449b49e781c6034426684d30daa2444037908f1f823fbc7e880f904a6279c84e8fe893cf01bc7e085f5058212540368f7d01c6034426986b301c2037c0308025004e027c1e589e70c5e18dc7e5827304f64b5479b81b5030e3e4284ec4592775423e23493baa11b4124842c16921b142068cf907f885a465a83ec029003645d272fce351cbd32c6038806f227a1b54658507388ea1d0a798cf3120e6065c79f4f318336063c7984a4d82d243a24f9c7430cee19c44f94a338bc21d0a513c07100da40740b38fa8934b1d0c1fe865b0ce6289c5268a330b622694393507b8aca17b283cc25111e941be2258650a0d701bc038806b1d520afc76b50698bd618aa805c7431f3f00a400d86730ce20ff276ac4f90a3d39d64a785269367038c01489b29c5f0f2c21f4e018bea1a422f6c0df0bd936c62b18742939b27347238e2b032239124e6c9cd1c62065c73a49cd8336063c71749b38ce619a4228498185820acc76a86cb1d79253e06f80d100d6249c4c0872b139a26cc4a781ed1b6210bc2158ecb0a06282c700861f123136c6395806b00e23b346d88f871f3e39de27f8742929f0384068807100de01ac014801b1cee3b3489e8f8707fe18844a78305196139de07080d100de01ac014801b085e10ac7528ecb07fe18844a785e5060a39da4d9c72b00d6037c06889b303da244c6d8842f03a63a1a803cf871d9927364828db7139940161189032948f005c00387e4944f19cc3368a4693030da44c08927144e24147cf93e3120d400e020808507ce208c3b75001a4d2162a7d2c2f907813e362189056944f289c4c0892700e200a400d8905085e10c4700862107fe464a513c981120a249c037806b0052006c7c68ea51d960ffc62f8a269f1b249c038806b1f193e7e7008673120d26066db89809f1b10ac7664f4b80d63b2a507c071141e10bc2188fe6941f01c40358e550856394a505c06d00d63d2a4c0c72b124e14844c089cd085e10c4038806d2096464c0b385031fb527363958973138a053c4e680df01a201b40f381d52031263612f903c93031cac037806b1d4a26044b98a0b13892606395892700e201ac4c084b5141e282c4c6861f130e103c7664a0b829e282a507ca150c3e283a505c72b00da01ac73449819302282c036806b029e39a27c5c4d9200505260a5814925353e1e21784312325289e513894f12853dee331830c9ef319e43a14e01922612d4490494f8c4224c425a894e9b6f1c5c1b28db6947f0b9c1da4a278c3a18847008a27096a26341188a3e8f530f143d44f7780e201bc0358ea92202095489a4e018c3a3802513c9810462289a7adc56b22f9283e507897b046224f27a5cf491e96393c036806b1e9f05947344f4b80da3d240358e869e933d240b4816b1ef53d267d1816720313d1e11f929502ad3cde07180d1099a23b49344f2d82ce413a794c5010e8523b607180d111d93c9e06880e309a6133436a924527753c560b381691f5d3c4e1b481ec9d6305a40b58f82924f1cac4934ea188d21d0a742c29105f939e6037806d06320d82493c52101c6034473c861f0c42249c26686cf27c536c6038806d00d6412c766816921b5249e06f80d100e2467c49381ed1b62246648c8905081e242a493c06b1da201bc8a0806d209e006c0138c5f124e094c128917f22360be41144e7981c6038406f80d100de01b403584d3234e413c8a08ed10b16317c2b1892704a609448bf911b0b4e0c02493c8f5127a053c4934e779d32093c75e4e5f80de01ac752913304aa43fa71ac25304a24432700c973046227526fdc25311e936ee33c82251d720caa6dbc06f00da0c441ae4db180da01ac8278ed102d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1794114457980d6124c0368e591c86269422b846d037a395c71580e301a2134c035806f1c96018448886d51cba39348a492c513d912de025821b0926281c036806b085e390c288857907e212dc2c69228896f01ac4d28a3700da390c0de8061096e1d7c07a8e2b08e627ca3afc75f097912de25b8872934b026404f8e2b08c6395a439c06b146e01b472181bd00c215f43c64579843610bc503806b0e56012c0368e430a2200a400d83ff10e613fc8058a148437281c1f0804b00e200a400d8e5b1c523fcc395821b0b1a12d491484ff13e6269210dc07100d63954771872b00da3dfc0de848901f601bc7e180610af23b74416878d0f86213c10d84bd10e71acc316421b8ba217947da803f04a207cc10d45798a5601c40358e551dc61cac0368f7f037a122407d856f00c23bbc416878d25ca21cc2bc85250a4e159c27c8549221601c40358e5500da3dfc0378fc30052006c72481cd0102053c7da81f3046d3bbe06880710036026404f8f091fe2118c05b4ee380de01c47e182bf1fc13b7607180710132027c78489fb1fe13b1e12f91d49cb7396c2d18ebe9cb7038c0688fe8940f396c5038ebf9cf21d0a72dc07100d6396c2818e4f1fb610bc7ef4e5b940e396a2bec8730af9281e03884ff1d7e281c8aa8fda9d7f01ac27f91551c9d281e014801b09fe0fec2b285ed08be11a4025806d085e413c8d2909b0a2214bc5034ebb81be03440f34eaf892601840de851111e63a7607c8253056621f483a876d000a020a49ec51112793a0e15c92c69cf3038c068846b1f3e133a739c2512585390671280f900e201bc8808f53007e0a1c46293170105389616882531eed1afe2b483fa8a2f006c2708ef0881b0acc0f9828725ce02bc206877d25ca08e2090c24f149d012e73a812100d61afc025859d0b52168c7698e9100d61cac28b912d1d8d145e036806b1ce606bc07e80e301a237640358e291dc21d0c035806f1d5e0acc0388ee901c201840138a4d0cf619b42388eef04e639042468ebb008a09fc973404b8d7e0484035804b0a2e3bcc2158e291dc11bae07080d10609145e0908e750d7e012c2cf85990a2e10ac0358e250dd638a47654e2580de01ac7148ea68dd738943a1848701a201b4035801b0dd639ac744872b035e264475a82dd0c5a19dc33c85e301723a6c0218e3885bb0ae403582dc9c4b01b403587430dd639ac74481af01fe1cac4dec48700d601844c88eb5013a0ae443e8779137a18b416ec6c513661b447718edd05ba3afa4dec0d100d6006c33b86790bc602e474d8e39050602ba4c8c0e1004e25ec13986690cd618b24bdc6790cea18b2375c5031f31145e73a85990e861afc0358ed10e56145c26fc67709bd145e35f806b1cea167c74780e101be0344035801b0be602dc74181911c7d137e339862c80971afc038806b1dce25ec71286bf00d601c4766872b1cea3ba42cf8e8b024214942818edb00d601c477480df20d603fc0368e6d035e01bc7548ecd01c2034403083290be63a7473f804b03e6026c08f89910e121c8446788c71126217428b84df09ba1d5c00c890f105a4a340a7848b047e1bac2fc49919246053c0e9899106c626f24bdce250d7e01ac0388e751dd201bc754806d1cda25ec19d8ed69337155c791497b80d601c476b806b00e2167c74580ff00de3aa40368e6d01c2037c012802712f627c438d8e791336063473f88e706e6121475b8ee50c9a09e2712c6bf00d601c473a85811dd11afe73a812100e201b435f8431085a455428e856709f638948e4905f0b3e43cc0b4892312161c2439088c710ba145c26e8581121d389e19491269c4b01c4036859d0b52418487a81691246242c3848721118e217428b84dd121e15243a18a4d81c60344367845b099d1afe73a918f0242389c2ce80710d7e38a47c391968d7f048473a918f1c4e16742cf8f850b3229348aa851d0a06242c3a189230dfe1c2447480f700e201bc03680610cb63ebc8dd9059229a3894207840b0a1a1c8446788c70eca07ec2f782c10566470c35f86c512413ebe32d8709085e1c8446488c71106217437585d3122e19dc4834f998052006c1ff867707f53e160388e291c8b43a421790ec9c4f389c722842f1c5239468e085a921dd391603891bd1c53140c8aa4e2780e2009400d8e271c8a46f2713c0f7149a01bc0368061085e39442d18f850a3a140c48588e91246416c7138e292332453c207840b0e12143439088c703f617bc15f91ac9f0b038c0688e5b23321cac9dd87431e2b133c758c6770c59396e014801b07fe41141fd4e51804a006c72291c0949b009400d8a4d1c8b140c0a24a4d80e201b4722842f237a415c2cf8a4c9c8b39148e090590b3e05a48764e458b3a16a482d816921dd17de8cb859d2331138633a874282431384090807100d639548c78e4489c30484038806b1caa17dc7f9843101f6283c7fa806d1efe167c7d481691c9201ac0388e5500da3dfc7fa859f1f5205a47ed872b00de3f0c491852511d201841f8890b122e1c2439088c9118e220c42e86eb0a2e175c26f84e1007e07cc844933c9c9301c40358e55141e01bc7e1802900360ff42f290791f6917de03881211fea16742fb4dd9a776133a2fbd18f024201ac0388e5500de3f0c07180d109a61b547248fd282430484216918f0bee279c6ec4e4984a6) (ReplayFast.packedGroup 6 0x6c7668ea51cd23b2c24981bd0a220f1448886d5128e3af42fa841f106637b471b93b5277521ce206814900e201ac4398ecd1d9610ac7684873811a4e9a2bec07100d63a24747842b1d150b762158eac811b10340a4804b01c2037c038806d00d60184013858d10e628546ec8a0f05ba3b6c7458e6d1caa16a43a181bd1dce02342448e3b0132011407a8def1d820acc3af92e70d6e09ec13f8eeb1d6e191413942dd941e037c036806b092615f47298e6b1d1206f42d487431dbe02343958e3901ea26f44c880431d6a3a6c16e85e30c5915f62be85a90e56283c4d2c7430ade24f22bec42b0926283c2c680e101be01ac03089a513663a3c0de85110e86023471f8def1d8a15f46f64def8da248126f6c099056603cc3c64dd9942a10340a4807100d63b347658e87085616a47684a1590e616342068149009601c403581b3142a3b34765849308563b442d18a371bb2145c71b4dd980d6018404c80f10f1a293615f8ec8946f01ac0388ecd00da39a428884930af9145e3a180e301a211c428b84ce942b4e0428e804b0ade073c0a4840d141e24f43a14a0f804a006c2d18567028a26924d9c06d00d639ac2158e70934b01ac5078e58927b1d0450a85aa886701b40358e6b085610cc7384873881a0524038806f00d63aa47528ea708563ab4219c5a30e5624f2206c07100de1034219843110e644f47e191530e5626cc49eca150e8521ce439893d134a281e2d18742934b24f42068a07146e01c475d89a51f5128de20680711e4e436a503c93d10e610cc020840d009606cc07b80e301a2134c266807100da01845038f7f02d23b8c48886d51fee3f4c24b825301061db4898887d1fe202647e54a079e52455249ec873086610c42068071233e3fcc194912704a224f246ac33b11a926ce012801b0a02051249ec06d00e2417c47a816921e61d0c2d28eba90e710cc218840d00e224f4503887303e626cc7134a0780e23fcc4d9c72b142924f62198041086210340a4804b01c60384068807100da0184013908120961b3c52689b3037a133c8ce90db0cf619b4238848f01ee09cc7b1916105724b9c13f830122f521ce2198431081a012c2b780e300e201b4014872b2232285482f918b140e06f407c825310e624f4475862d0bd6293c33b866b091e11447c04a1581c603443678f14940f1d042b785ab0a4d27ce14380ae936716a4476487381c2037c06880710036009c36786690ce619d436289b310e524f607180e101be034403880290036009c31186770cd619e426784510d6221ce13980b9238a472c8b7893d1ee510ce2068149009601c403691931fce415c0de8433237603ec244872b274e21cc87485a50e862854038806f229644648c282530566281c4f9906904712856038806f229607cc1949120940f01c4037914b05660184972928d105a459c04c91691eda0a6c97849f380e201bc8a580e101be034400d80270da219a433986750d8a26cc8c28273017246fc8dc91691eda07e449ec637267521ce03891930e563f9c2b781cf0a4a14042d5443380e2052420691931fce26940a4840d00e201b482b85a921d205a4257919308661cac2bcc837124612de4678726881b0524038806d085a10bc25b8873081a42042bc9048881b12dc040842f085a012c0a4806d081a24f482c440d90e6103426185690e563ac43a14873896e10bc216814900da27cc4398a0702d2269482c4a07a212269607180d1134a134a4f9c07100da42048248f27210912de0258149085a10bc20684b713cf144448549a58e56441a439c9e71fd512de24980e301a201bc036904920b237dc6fc8f7d206a1cac4748923096e134c49087270ad216a446788c720361d9407b81b3123217ac485850f0a1207ec19487432056196c1288a4f0d8512de39584c30a521404887440d885e10b40a4804b01c60344036840d096e1cac292850110e6242c28889a490e7012c0a4842d085e103425b872b0a4a140407180d100da21cc4d2cdd920b121ce040893d009512de217842d0292038c068807100da420482484b7099a15e60b485a921b110360368f7d0a22103225bc42f085a052402580e301a201c4037806d2102412489d84cf1d5e1b548bc440d8926038c068806f00da01847f58f7d1f82279c26781bd0b52168c36a85171f4e3f44783816901323a720a4c01b0052052410dc3fd0bc239dc1fd41499c52012c10d84b70af22854288858d092601ac0a48e59134a11b42d48e2b1c8e03c44394149940e1cac025821b096e15e450a8511037a15a4249806f225a10344f9846d08c63f1c6f78ded1fae3fe404f83cb029127ce03780611e1a3bf478084570b523c2c77c809f02d23a72206c4930ad228540de872b225a27cc22b84c30b5203bc01d80990a2206f4249806f00c218b431585e50bd628dc721808102d23e742068f9a9c8701bc0308e9d1f62095447a4a3780de01847de8fa11faa3ecc0b488e326ea4cf24f9c9f31fad28562b4806d1d7e3e0a2bcc4b700d6086c1f0804b00da15e42888e4313ce3e0a2bcc4b70096086c2498a0707c201b42bc89e71f0606f450a8f0d046b11cc83941498566094c07c80611d3a20b403c92c50292107c009823525c128561f089e70e5627cc7eb91190e8613fc91449f381de00ec0378fc700c2006c0138253056610349738fb904f6)) (q (ReplayFast.packedGroup 6 0x4a8c03e811b03d643840f7c1bd0a22054a0f5c04b02361db4951876f007a01f4037806111ae237c0d784070a22102c3aa9143012f08cc43e408d8eda4a8c03e842f085a012c03691972092046c04685a90bee436428888d6811b01f4216806f227610bc8cb87750fe21db441d929d01c60384068807100d6009c26989110d661b544a39179092a17d415b825305da4b1c346827b2246457a03ec04b01c60344038806f00da023404b807d227a412c0b381eb1f0e467c2d484cd09a624443598cb10daa468c8bd82b701f24edc3ba87f105de0ea41d393ba83d701f4046804b00da01c48258167023600f404b81eb233e03ec0f7859f0a2507be03e808d009601b4038904b02ce046c01e809703d6467c07d81ef0a2746840de848900da01c4825806f227a01841ab918d057e0cec47792a883df15bc73a41eb80da01c482580e301be034403085a903de133426989111ec6115c3598cb10daa468c04c80ef233a020c8bd82b709221db43ba887d0fe206f417791a1075207aa10bc0d1003602da09fd07d09de04fa0f7c0e301a2006c9d9931280fb1afc025808d012e07bc038806d07a623e4289816700fa417c821902d20a6085c4768f1c842f01b4038806f02ce40dc01e80d100c20264143930d042e41843e18489225123b606f80d10036079c05b85a520e5144e046804b012e07bc03886bf11f2144c01e806d11da03ec041876d254623cc6fd90430236076c8c048ff837a0542479c07111f207bc01e806f11e644d247cc72b0052006c83e85e509fe0ff49ef862c91e701b4038806f206e03ec47480610a26020c3b69147056a06ec43e8485120e3904231915091db023404b807107a607bc03791531bf6462a35fc72b0a4e025c2d28743011a012c04b83d30b4a1cac35f8167124604e432d85250dfe037c01285070df6138c485890f030e1c24397855907021c8c1c688fe90e7037c06881e48eaf0b841c783b48d7f01c40368f8d20bd0f4e06f80d10b52079a0f7c1ef01c237ba0f7c3b703dd0e9e06f80d107a507be9cc81ee812f0234025807100de0e9c86086bf21a2025c4398757053a24dc85a475790e60a84038874308de11cc3ab487381a2006c05a4771a0121d0a3abd0e9086243ca04bc0711e7e03bc036901d023601bc8608139144e038406f80d1004a3cc40c2836d21ca06ec15f833b03b64d743cd8251273e42d41d083a905fa09ec14890c900de01c486081f9057203bc04b46bf809601c403683a7203a046c03790c10272023451393b70eda4a8c0ed90e48a17163428543a7874e0234025816b01ee037c068807100de01b4012801b0336063c35f915320be3dcc85381af016a061413d836d0eae4c14149912722de4cf40f982b920cd1d5e036807120be01bc8a9918b0eae094c9ae91b08d7f012c0cd808d02d603dc03880d100de01b4030801b08621afc82590371e3a415c05b80b508e61cac231827b225a41748218757013e12149db82530eda1dd443e87f103a20baa35fc02501be012c04684310d7e061c0cd807101a201bc00d87711ea6452c05b847510e61d0a3b8c1af0096037c012808d08621afc0c3819b02d603dc03887711ec63db43958873225a3d7c3ab825326ba3da2439c0290036159441cc4ff07f51dc6068801b016e02d433d80df004a49a40c3475780e20acc15f91808d7f063c03880d100363cc48508235016d191e83d93ba874f012c07180df01a201c401283a7099a134c28b93bb0aca061c798451781c6034447693f10999144e71280711eee094488943a781be0094038804b02923cc40c3856103363d8c3a1859d0e5624f20a4c0d1003602dc2b48516811b01c4035804b1d9a05241d38e8b011a01ac03880df01a2006c0cd818f1c7639fc05b80b50ee24842285c58f1ce910d604e81f90ea90e9e035807100da39b408d806f00e201ac754806d1cda037c068930d03ca079c77483b70b5206f47608ed71dce0acc080833b091223cc97042818052006c2b386be829301ac03884351dce0234025806d1cda3b340a4814f02ca053474585a50b3e3ba4395874312f61224037807100d63aa407080d10a160a0415982bf05823b048738fb71dd50a06289806f00e201ac75480e100c2009c3c4882d101a4b941408eb704e209cc1b686451dd60e9c76b451381c201c40358027013a027c75b8ee50c8e09ca285c0e101a201c4035801b01ea040471d8ec1017219cc1db8302850307e415c823f0bd618ac3388628829301ac03884351dce02340368e6d1d9a0a042d2859f1dd206f4289850b0912052428e93808293248c3a188e9029201ac0388ee7009601b4736811b00de3aa46f08ddf1d9a038403080490e4237bc4638ec103f60acc080882d25521d5c19c83c90eb90a060358071011a3b349c085670a3a01ac0388e8b0e86241c32d89230e1201c40358de11bbe012c07080270cee19ec336891711f2247413987210b623adc46491eb0502067c44e443785661d7a21ac06b00e202342d48e8b009601ac038806d1cda05942578ecd0e5615e421b440d8dee141a046c06b00e2012c0468ecc82931c8441c8434811b01ac038806d1cda037c0688527129e023477381491e263a2a0a4c1650b1e244a046c52101c6034426688ed27c5012e04693a701c60234068887309a610340a4804b00e201bc036806b00c2) (q (ReplayFast.packedGroup 6 0x14942b382810afa167c19c842b05ba3b8219cc59f00d63bcc16ec51113ca137c3a142818e5601ac2d4859d134a3a420fec07d03fa085e10b852683fb02340fe872b124507f62c688e9027e01f4025813901c601c4037806b00521c7c48589190a4a101c28885150ace141c39086f30dee138c46786190eca19f434e86a31242247422a865d0d761af4257842b05ba3b840fe859f1d1107ee33b91e4827f02343958527027e012c046816503f60a043958339201618b219cc3f1120d07ee9c0808c827f02343958525011a1cac02581fb09e20ce41f0813f0af210e209fc4ff009601f404681fb09e20ce403784350f860e9c1d6890b0b3a144486390d51e8a03e409f43ad809602340fd84f106721cac1d644f1811a1cac0fd807d00960f4c47c84f102ce14341d6c3ad09aa458a286c16700de167c485851122b641e489544f1811a0f4c39581fb07c201f40358439106e233c75d859f1de614443938a18886f155c26d84f0875b244c2ae859686731cac07180d100d6059c7478e79140e14a426984ff2775085e4f3894e83f7012c10b8165120e012c10b819b03f507f60b28487085e046c15988ef081e144428a850d03f907ee046872b03f60fc429241fb8096085c0b2808d0e56248c37f850b12260a0447480ff035e01f4243842f07c2046c03089171216103c20385150a1a1c8446488cf118e234c44187d3103a0eb40fd8047086e0ce48ab89270f6e0afc0ef819d075d0ce6037806b067110de14081af00de01ac09090731c6504860f9812083f701bc03580611d26377489681fb1d2e0acc2f743ad91d2018410985db11ea198c12d843704b1085e03e842f00d60eb42898ebb1c62025c10b4513811a0a0428945e19f3e178431643ad811a0eb427f85138e863e7c2f0840b8e5618b21d6cf99005202a41d6801b0a260fea1d6cf990052006c1fd84af243e48a219cd12d1d4507f607f81af090e046c035806125ee102c46f92a90ebe4a3441e81df06721ae435b83ad05ce063c0cf8a4f258e07f44358de31bca47c2435c43f088214d4435863c924f03fc0d7848711be4aa40ef833b07220eba488d0a50b2d243e2ce8f7091e7151c0c348ef835e03f483a440b8f2a102c98e48eda6224ca48b348df8f761edc957887d0817102c0a942dd80de01ac16e8ea68f1f168c90843a781c603441d344098b46134a1d3c72b0daa44641d3413f82364edc3b692a303b61dbc3c7803d00c2102409f90b28f2306bc08d8791255e1eec0ef819b0752105c7ae48398b1a06bc07b80e101a2006c3e18791255e48dc3dd877303be4cf41d480b7016a130c18293b922211e460f781db2359191e0d780f702364edc12982b30eda4b8c951929d11ae103c2058e6e881302642044435885a10bc01e811b00e201bc0308e45218a085c7a1809901de10d485c840983e6102499e8407211110d6077803d0036009c2f2813f04521e4413d877d1189085e8398216881307cc128809901de4cf43b692a3253a455c0a98409018e08e2119c4ed0df902360258139011a282c035807d00da10d4734842d085e41241198f2c886b012c0468167086a01ac0258139011a282c03e8f4b08563b442d48f268be7147431644358096254c00d80290bca0ff483e84ff004e3cda046c06b011a01b4734807d13ce10d4046806b1da6167c73a4435811a01ac21a8ed100fa121c025806d1cd2046c07080df01a23a1c47481af01fe142c4898647255e054c2888ed3031e17cc73d464780d601b473481af00de3a940308a4d105910d6035806d011a39a446f84350f361e7491b88a70c8e3a1c47481af107216342ce8a371da520e6035806d1cd206bc03e806f1d4a038c068807100c2134c48889810daa251c75e849501fa1e22323c07d00d601bc75280e301a201c42d484d312221acc4c08947092a380221ac0e301a220e42d484cd00d6023441c85a901c6034426986471c6e427421a464788de191a41cc06b011a01f4025806d1cd2046c74381af02a6144441c8e748c8f038c989443580fa01ac0468ecf091a027c02588df1d9601241e2806d1cd2046c0378ea501c60344030819b086a3a1c2d484d313021b543238ebd1cf603cc0da931c91bf038c06888df08d220e48824435813201bc0358ea501c20184013883d0ef61d5421a844103e63acc3178e9904e609ec14880af01e63af246fc0e301a2133441cc06b00da0234734807d121614442ce8ed28f8739e407180d108da133435fc2810e8517de3688742811b023403f88f4812f00a400d84731071023603e842f009601c4037801b004e023404b908122824cf49db911b22fe41f42f284ff0b4e08a204bc04b011a01f421680e301c20344037809722764cf49db911722f2118699586d5053e0e9e50384d2812f012c01e808d010600a400d8e79012e397c2f28ea107f9025e73c80e301a21b5475084ce811b023404b83a70052006c10d84610a27117c3a143a7809601f4217806d209e046c03791410ede1e3c3b6803d234a027c1e59157027e446a04bc08d012e08ce07180d10b5207ae266908f09a5025e0f5804b00da23a43b692a30ede01f4217803d00de018486f904f2282237c0d7811b02a6101c20580970ea907ae025806d00fa10bc07180d11cf2281c266846d046607ac2b789270a4d08ce80c819b1e3107ae02588e90eda) (ReplayFast.packedGroup 6 0x41526cdc72f0e5a366a753c2df05113a8e16d83ae9d4300a44824e9d86420dfa74dc4a3094a390a74bc5b50cfe18f2749c381070602941904e91814602941c14e8f81ae162a190c31f064200da60fc7210e161c2460f4e279c4e1d2a746c72f0e5a318a4d1c8d3134537966f2847e9d130b141394e7f879e11425f7cbef0cc219745f84c099812198432e8c0a9c9b1cbc7264e7b913a20541da4d8d8cfa1af2604cdd70cca30225f7cd8d0cca2fba434c86110d1279e4f388de93df15744f747b18f62069273cc4dd0a6539de2e486fc9ceb15742ac8dc09ce302040b94e6f8ce64f8a736c56309c6017c02d85069cd7367c5fa87c316f91b7633a86dc9b3315642ae8d988ec71d8c3904a1386320e1a444c3e312ae284c4444e6589b636ce26c8db29cc71c3c92e4e6187c6348a716ce2d08a5397e44288169cbb017c1ff4e4d89b6393272dc21523d5396678485111e1d04860908efc9c6338c44444e5783024e5c2a54e558b5e1c1c8f54e53903a4c3a728c11127ce0bf2726c7032369392e0ba81a49c93130c2d54e4790b61e8c0b94e4583a64c3a721c7130e8d390602b80bc9c7f05d42a54e2d81d2035c17e8e2c9adf157c2ae8d6e9c77015c05b4e3983b21faa71bc24f075d38ce32f8d889c63216427a4e2d8932129436b4e2989d6060c2a54e278dea0e02712ce8d09e9237e46f874a9c0313748f84dfb8e5a16c432f8df9a45e17526fbc7150c3137be0ec81d315d937b60a783429bcb115424c848093bf00a44ef49af805226ba4ebc02913ad1c8e38487229bc70b1413c4de18cc625926efd3190e4122b632f8eaa911b22344564ddd8e3216f430c4d87894a0b346c34dd98e32186244fc17b113d361e13c803508a924663838f1f123132c61ad8c83838e04b40c34bfb8226134a55bc4b51221293e3958e86949b04541824a4ba4421bf251bc10126e51c9609e8724946b330c86e8cbe89ab135439346b990f620742cb86b9076928b620785f8944f0f8c9254a25a476186229dc53b23b90c1e0328306943307644884a158cba374a507c1d5156d27ce01489c293df07640d249ed840e0b2c13c49e78e9a1d2c38c857c93cb1c4c3a549e383b234524decdd70cc637424d9c0fb14491ec637f87b0839b017c0e640bf836e02fa4d2c0fb17f50dd650d8374932302644f64981820240ba4bec06722511f7e0de87de90c70aec431497b89164afa3b0c0fb0ec1101e1c68406827f19bc09f4043808627ca4b6c1b913c5255e32f897c92a715944b64947822a43da130c2bb04c1250e07f920a927b03f48f14937891a4742472c2bd11c9238e03488e28f2308243c844f180be13c216ec48505b9249e0e488f280fb041c03e492385924c92490c1c302b924760968a34923319744ab48c581de231248bc66b13dd025e30280968827072420949138c964942485c2cb23d9241e229845109c60f3c28348f98bea15e247ac4ab059a03aa474c4a71205237e37a837e90d70b441df47678ece478241cc1ff048920de18c83588f8708543338ffc8f830b1c125479186920922376c1ff04911afe85586528c8f1b0c85687268bdf4a4404245ed86260e0205dc1090175178613e93468afb1294166864d0d6115e65238a4a85d307e41744517871a320a28ac5150a2e198c6c245179b1a145632e865f1b0d144e1f18b5a8a1b1bb435e450b83e60afc11b404d82060132278c2910bca137e100822888df158421ac4e30a9510ce07a848b25cd101e2ac927487a7172401b43ad879a4ef216ec3c7087d0a063048a088437081c91f42198bca017c1148299140e1d0c23484ca842f042c04a41fd8cda172c224865082930bf433a8304827f09ac15340978de21bdc93d808d858e091a03ec29300b202d2030c3c5090e011408e92e70efa05349628418809717d4516402980da01ac030807d01be03440a4804b0052079c730402981c60344014801b011a133410d813e811b10b4217809701be0344036808d00da0f4c234901a812f038c0689105085e01b406f80d1011b079c810404b829201b4030807d00960234216842f03fa025c10c910f042d086603685650bda08642348f1b0322403a10cc06d042f066c790409783fa085c04b846f027d085e07180d1220a41cc09f41fd82d603dc217803d00da038c068806f0052006c266813f20760ff42e885e5206209440f9933d0ede1f040cd821926a63c82046c061009601b4035808d033638b2046c06b00c201b40a4808d00fa145c09f8e71012e142c395912d1cce41cc035806d00de3994014801b07fa1794731824f12850526030807d009607f410b842d0b4616a40368743029239e480d819b1e35085e0fe8061011a01f45038e79086507f6030808d00fa04fc39585e100fa018435f813f80da26cc216842f20b1018603e8071027e07f4216842f0502085c0308e450b3e0b747284061842e023403e81fd085a10bc09f82810e5601bc8a6804b02ce018432382dd230e470488c83a78b321d0a10bc07d03fa012c0b3821685030f4c02581fd02ce01f41408216867315ac2834281809607f40b388e900fa10b409f811b011a038403780610b1a16742d1828101ee0b748a7864710721e4216ec04b03fa059c4f3807c850301bc03090ef217e06f42498511074e3a7486741fd80fa012c0fe8165027e02349d3872b00d6)))) (q (q (ReplayFast.packedGroup 6 0x14da7bdc17b24a5048e091811b09e53a3618583409c97157c8064d9983a640526c3d1cd0e4131de18583950681318e31e821304ba0a9a62ec6fd09f60cc2624c84b0971253e75b894e982b20f422045378cde14da508c6171f6127be1c889ee93030adc4c04863836e218a34ac6690d2918ee32f863a8c7b197c31e49a58abe36624c5c64d1b0d25e632f8978931319dc508404381e6010a4a9c66d12a5258e0928920928300d4831406180ca018246bc72d12c5217e39793888f7f0b0c97f47ad863e0dfa3ccc7011ef51d9e03292a88e4b06c43df447b80ca469a23cc47b0e8211e2391c43100820212361c7cb0ee6020c00382388d5f05a44d2842f246e235c00a80050f311a7e3808f8e81531abc054838d182902a6357869f0d860bdc63180a918fa2a441c8839318522ecc7ab8c5d077e1c2414a87430e4a159c62b46af92821a7c36182f718c6156462e80a918fa3a3437f87430cb61c8a222c76709e50bde2b08fd681531b0c34f80a9128216aa054c0a918521b0c3578c3d0a3a315c62e84d91c96217c3e88a910d3e262c4c4856f0b0a160c93980eb18ee2cb40408b2d06d20f0430e82d105ee31c412d8215176502a64a080a9071e1eb2054ca9103a6147462b86c30d3e25042d5858118c6155c7468c5d09b21c0c548813d09e6216c42a87b5035202a462484450cb622fa7fac05d24920512357d2630d5e31dc4f28c5d0b02318c26e856f0d86147461e8c571c96217c9394ff383a63f92361c6c31fd716744f246c3989231742618c7b0ad212bc34f8c7d23c2233c3b28ff30d860b441df8c7d18ba478446787651fd630a27f9cc490ad2246a7f8c59d1c853b3676687209fdb0b9c8fa4feb98f6475c9088bb29fd301741fd4fe7862e0cb2725c69f10a6219c4a085ab0ade16046318557086e14cc1f083e3087631249d58c70928315a4624470582264bba34fc30f0d3e30a42d2871918ee1c4c63e870518f613845d981cf24ee234c40e930f16591c163898c7d0d3e30a438285a5039e1c84469881d0eae1eb65d987430cf6312234fcc5d0e2631f438c8c770dea169434f856f0b02318c74684dd0ab21bfc93b87431192196c433889d0a6a0e340ba838118291a7e62e871318fa2a440f081e30e3231dc38286f50de616940e7898b13121d3434f927711921d0c32d87ad0afa15246318e8d0ab240344a08393182a2ecc7138299030e049c19847ad8e2631f437f86f50de6169432d837f182a1cc41c6889d0ab2157c6318c57189215242a5910b02f2141a34fc69f0f591cee39d8fe292830e34398894118ae04f47f28fe318c6216c2b0854b0f6a392a4a0c56712821d0a7f2c55909b604f42799265080d3f861dd8fdb8592440a7ebc5810b553f560ec855d0b253f4e6c7865d1b213f4615682ab05e209e27e5c0a1014e11fa09bc6f30dea04da726c5571c993f0e37c86f106b53d3e0e0818c9e9344e41288ec885e70aac15682f304f11a6e34d8fc30dad0a2612f82889c9f3d247438f4f1c9d3f261f784e50a0d1a5634a86529f73029c7dc4fc78ab6165a13ac2c504e93ef60748fbc9f870b1416486529f830b141384ee181a63b827dec0d705f93eee189832c9f730f3c01b4fb796fa08c46d041538236054a7cdc63704c53a8e1ed844e9d330e3c7514db3888e11da262c4c51b66367218dc71d06361bf271acf9b1d3238d487f435d86ba3ed609886fc9f3f0c5418b803686370c6c7da4f9b9f3e3e6a7dac31d006d3ece24e84cc926300a44984fb1859e091a7d7c33306620c441b54fa192d60cc418a80369f3f09541278ea49f3b0e541c4853a9f3744cc71a8ebc9f3304a409586fc9f1b1cac8cb4f8583f202fa409c2c90609111623e8813088a48aa7c1ccd51832053c5574f8198522aec0a78cf69eff00a44ad4f7d8d6e1d7a7bbc3cd084918ee2d8863a9e770dac1954a2d8cfe28b26c6cd8d1e753dce98484bc8a1b08542864ebb9d76230a7b6c36907793da639590489ec71a843a44d978b061d32262c4db09ba365a260c4c5098203aa1e9c5c707a5396e3858e5a87d70fac2834f5f806a08a272dc5b10cbe396a7aec4b70ba93aae2b78eaa9ea7053c80c486989ba21a27a5c05f27211d8e17087629e8b219445a4f3784263cda25bc887096d3cde79b872691db0ac44764f3f82021adc15b92d49e6f47a479d4f1f9106214c79d8f1f09e521a6388814f0ae221a2796c36b24653c9e1f18d2490d321a429a450d8cbe0b9c2868f3a9b1b220c6c64f2393ca3bac2c54f21829e1cac820488d911a18f278fc139260118f62d8863c9e3b1cb49178978916f22dc3614f1b871e0b848eb8ee3075d3c56170889d1b1b22bc6c692629e2723042d892ac9de716d4387867f1ddf08c42fd4eeba4c612ac4f2486990d21462774c4a30b15364e93182cd1ead2b8e6298ae3029e364a773c86511013b961ec939c9bf71c046fd49658dfe2592771c76510313b8607384cc9dbf0b6c8e74edd8cfa15bc721464785ce191a76dc4ab0b153b5e38c87489da719f49314ecf84ba3d5a766d0ad0d851b06170838f0d81394e1c781dd1ca61cfa762c2df0d793b0616f86469d7f0d949354ebb90ca14d275bc56f13c93ad633e8e429d670b8435e4eb185c20b7c5a84eaf84260a3a756c4a308a13aae33e87468ea31d4441083e6916b136c45a4ea98b7a) (q (ReplayFast.packedGroup 6 0x12e27c4d1e300d23c040808255007e021c3b6929d236a3bf415981f3238a08dc7888335095612947878f0b226206f40dc8f891de946d68f18f010202095401f80870eea1fc43b68829090648942f5922f1e2212ac2528f0f1e16027c80785111dea247477b8f05036e46d2917cf0104aa040415b86b722e60bb4914c27d1dfd48969a88f0b094a20ec788522382160d1c71591e304aa00fc8f4521f8412081c1bf521d82c63bd2905c1ff04120cc28ffd2051e0547b61db8f02a3d303ec04351e3885e10ac7158f611e0d150616684a50c9a15f42288453006a15042708272a3ab472477e81ff0202229c24a8069107617ac8b98eff22ce3c140dd8ef5049242a61a68f02907710bc41d47e18c6e40fc3f08811213d098e15e826321521a328e8c2c505fa1bec1488330a39b06c478251cb849e094c77d8e2b2392474c78651c9a38a471e9748e2aa38b0404160825311f310bc47c4e7f88ae39fa8e1c4571e0d47060df81b71e1e151c77b483b890e470441d88472041470615b86b7090e1a428dfd1731dfd46f60d581609f13407c77b46078c0e3e2265bc72d196d46ee195926b1e57016c0a246359e5618d265bc72f0e6232da8dcd08d1d9546d615a901c944703ec5119058a36312a45088617006a4e728b1c09d22c546be24b887ca35b03bc9114c15a0b218dc60a8848a34f0cd447251a3a2e645ac155509f857a427a50cc3911431468683a847b233b005420c518fa31e07540e98b50a31f298c0ec8a56a31b04cc0c2518b821e1f3229ec55f17b5117e22f853d13e9461e0ec840686ef0e24185839506ed46161c5825f05c21daa7e5c6771f95460646d87b3034945be26d813d09e545a63388fc49f9715ac1f88fcaa2c70aec3b350c38cca430a8b0d2df23a9411e86b8169208d3ce606e80d9143614742c54e7b8aba0e3439881d91cf53cc67988f389433157450c515f8a060ffa206c56b07e210344c44e778e3239da8adc72b2031455e01984e91bfa423c2a451538aba33ba749ce9304d23a72749c03703063a4a8a8c0a5014e022209fc26b027e453e1558107016d087e2e1821f131136fe2ae85591b7d4536396865d2019452e9198fbb00b6446a8a4c43b0c7539f673e8050a28f151c90d423b83e6094411d48958ed2225289ad375201d44b63b68082a25711b446e51298376054a893c0fb0e453c7632f8f1c930304044c0512184be0dea88dc26b04de08a2777c70f1ddd3bae1b48eea9fc307140e08e269dd73bac4f292631fc20ef288bc3950e620e248fa489785a2225a53cca790e8614842b58ad69fdf182c1ac43db87b6150c22a4af58d463b5a576c72f207529e656b867b14f219b45788fef15da1c6488d911715ea449c10990a324662a34551870b04be1c8446488991ed618f288bcad70cf629e43368af122422bcc88b8fef15da298c10a82df1b190a261c58288a2372b5c33d8a790cda2bc48908af3222e3fbc576911b15ea0da45318eb1042a363288dcfef15da2b5c3368af10b6219ec53c91172235449e7f78aed15ae19b457885b1222e3d7288dd11b1eb91aee33e86baa247015405e51218c3e149a88dc21514c544669168618896f085425b9174a22f3fbc57686630ff22bca889d2b924fa444618a832a9fdf18748888fef15ad444633b8ad69fb712ac7ed510f8d46390a885c1c907013a361188e8ca213018c07c82b10f11441e8568255217144062b08186943b0f1c2208a1d07cd43d692584d924b541b6337826b07060dfc37c8133124e195a34ac5c50d293cae87a906d1e5543de093812b0a95023e261808ea1eb066c79548f9892a23e2879c0ef010d43be0d880ff0f1943b635884ab0e9543a61668278a1cf1c3c1188c76a0e3126c213476ba3aa0e543b54f3d8e06157c44e4f2f9e5e065c0c78f3c9e5f3cbc0cd90709e733ce478450e5a77a3e4e01192069e733ea40c88f929e573ce40c78f2aa0db065c836443d887a03aa856c03f2159435601f8084a1a31ef43f750cf8496091c1a7927aa193083c13849f5894627d2863c2072183182c12350bf8a5e15ea85cd33905d542d615a9298a167181437e49fd93fa1d0a856c255010542ae08a84cea14f0f2c246841aa14b00ec04250a18cca198c5f1509d81a6039c2674e7f893239fa1bcc30b06f1423e0e48184a113072c0b04981856e4a0c4c0415f9e023bec0af8efea10b05947815081813a0ac413e9284a0fb043c04a507b821e134c25884cb093211fa83cc20705960912839c01f240d41ae9c5906986220d8c02d832ca0cf004400b92ce9ff719ac7fd5063892e1a4a830c675054d417e2258dfca0bb15842c0854aa0b70b3c1254a438ae2290a82cc4850975415e2ae830c9c8f1bdc2a5854f07ba3ab227ace4709e94156251844e8d331a64329505384560d62825c44d0a91410e1b1926aa07715641c6889c98c70d8c85148978b62221c44b8c630ba940de02f8fb8a06b498429a50319d6e0c32789c7011e2540be39881d5071a2442816cb6716d219fc5b5502b8382028c08992b2a04304049bc501d80c64d3280dd27b04913b9630891f88f231e449ce8ee5006a0d3c1245015814a0b2c075500f891a0f2c20c500b825a249a804c1bd26f53ffe084849908ba02dc011844e9ff716fc3294ff98d2e194a21ac56308693fde11885fe9faf03e40434f8f8b8a) (ReplayFast.packedGroup 6 0xafc07380d301ca1efc0aa8ef901ee23547398f0108c23bea3dfc07f1dfa0cec15f81ab01ca1e6c9cf928d0f7e094c780841714230ea41d247bf80fe3bf419d81ab01ca42bc28592d701f23bec77f8f010c270a44309479187121daa2f0c48f08023c2a1fdc0fd01f20d4e77c82171c55082e07c90ac82ab070c0e08ef5253e3bda03fc07f21520fea03fc15900fd047e308824680ff01fc7888ef51c5611bc0aa811e80ff28f40698021240e01fc0aa8ef480ff07fc1038eff041201fc77c81c11dee0e1c782837326023bfc77d8f01054a09f4582411f9df23c140e28f0f03823bdc072820b048e091451e85eb066a3c4494f849705861e6c08f939f114e03e43df420b9df23c140e08ef700fe08241038eff070e0dcc52a41559c5601fc07b816902aa3c4451e81ff040e3bec77f803f01061dd43f885e11e0905567158169260e055401f92f91df505560b4807f0f2203dc0d58155010600348b8415588de018c03f81ab01ee4c4c940407f81a603941a9807f04160554122420b841649221a9c20b1dea034c07283531c56481c01090a904890d4e1058ef501ca11bc7888f0325b60d3441c420b81ca082c19a81591c5601fc237816901023c4477c92db038207140ff915921223c3c50885eb1e12402428884930f3a20cc20e420b81a60394122802103fe082c9038e2b08de4b6c788420b81ca091401080d3240e01fa0acc0d301290556010920680ff06ac0728e2b00fe45648b9824b1df64b6c77f833504aa4964788809d057a3c0477a931b082e082c7868ef9255203ec0e090910ecd01fe71580630356034c07285eb0c1618443078f111e12125403f8ef5038e070c7828ef71df20b0c04d80f70f524c7497b8f072592229c34886b302aa091483c81f11dfe098413d82df06023c020aac0df01b2090c92c835302b2419477d407f8c163c443088f09092a38ac98f807f1e1e07140aa531f9c56034c072824520f207fc77d82551e024f8498dce2b1e06095478083b702ab082c77c407f9e12144478885eb03560cd40aa879d1066482c20f807f002200543b3931385863c1251ec0e5218117862f08a3ca5b73bec12a8a3da6023c02237c46f147a3be2237c0e502d23bd4781846f1dfa0d3496d446f81ce4c1c0b48ef51e061cac07b81ab00c63c1416181c71dee026c3c4887125ee229c0e58f0f2626418c3178f0f1dee06ac07385270a4a1634237857b0a5e3c2c22a8453079e139419c5319920648ec293852507ae4c562b38506a62717ac2fa84271e1128f60e18a3d1de94c1e24a84911e124c0e9168f0a8f7f1efc7804a3d82d23be40e28a3ca417144420e4791866a0fee072920b0489082e71580f71e0a06ac07380d301ca018c3c883351072091483c824b1df6008401a820b04123bfc2f586110c1e182c12a86fd1e123c44780849524ca1ea49718f0721aa10bc78684f90daa0fec97fc30123ce134a3c8ce2b01ee3c1407392f91df609547808f0326023c4497f8f090c221e42980c0e701a60394365860b23561ac48b993d6a5ff06ac161849525fe144478781c91dee424404d8766a5ff11ec183809d25f7004477f841f0bd645ca97cce2b01ee3c1407281ff107228148ac8f090e3a182c78882c3092a047c77b81c90e9d4bd68568efaa5e741e404e8efe8f0f0a44180411f823e026c0d580e50f0d4bbe19a8244a5db481c71552cd856a0b0c7808f11022a127c9b047ad89463c3a2a2c097090e0b1c07d842f0a8a4bb401f92cc8a8b01a43b692e31052106c2f59173048e092c77f803104120d5437e8f0524ca06ac0df81b71e1e3bdc2a287ad03194bb621780fb090e01a48f4891d1dee026c96c85eb0c16106c78892c51e0a0b0c0db882ca5b709140188782a5b30b1c8b5824b24b23bea966cefb1e060d3493e52c7890a0f1c22052c38042091a8b3c00d02a124ee2f5893b1e1a0b2c77f82c71e020b3c7888065055e03a406a916724ca229c96286910d261acc31b8f0b0c223c2420f83c52387470c267493b85963bfc04e82c71e020b3c7888065055e040424586b712754afe1b9817ea56706ec032833b1e8e20b497092e5002608fa7a3c00d001e3d1a4f0c23f252a278251bc6b7146d4ac6152827d04aa2c22956c3ab25ee4e7c19a834d0fb24bf477a836d1dee05a43b3811903093ed60978fb4a5531214243929b9e161004784529982d2487294bc51124394a4e244931aa50f18bc13c528580d604340755283885e1674786527586da0612933c1b1056a21f2932c09d057620b2930c2b305723c049b68efea4bf0d1c243848509163c2492ecf0b1e22496e3048400a4b30944929cf03069a3bf2832c3d120c9494603790ad01063bec01c81ff008200dc1e88f06a4933c0c91fc34d1de93dc691280ff00d2121404f90831e02431c7b891cd105942fe09693269ee31214962900f01fe01a404f90c71ee23c3c0d9858f0a221e2477a8871123a42fc77b4f71a39a3dc291cc91d1ded3dc68638069013e121407f931d107a21f4242809f25d23bec0908f092472163402980951e0e034c06b8f7105b904869e585eb0c22048291cc485108e014c783842b0971431e15782b105660adc77f8efd218e3c42912c42b00a63c1a8dac2b3090e01a408080d7095612947878f0b013e085c77c81b30b1e21f442391b508560d2c78351b5890e))) (q (ReplayFast.packedGroup 6 0x3c22520d0a91dfa04bc09690c1006201fc831862f24a63bfc88f82e886a31f7401993cd1e123c0c84490a91dfa17d4033812d1dee026c86081b725ee4a34098812f003e00c419a835105d208fc95586fd1dfe07cc8e58a411df63c042df911b21e11f7624a849125351d3e38c8f11025a3bdc0db90a91dfa019c04d8131025e430408c803300621bf42e292531dfe07e41b987dd04ce18dc78592870f124a840bf852b24561d3a943c03324c3122c24a8f0d277a3c223eec09b218204643ee92c925424c740bf8495092214ac78492411e15494e1c08278a15342a4929525d88860db494352598062091a929c0310489430686093131e2148e621792251c5543063df82af006243028e9c2c11e2201fc24f9260a37f00d421251b183664a4a4f0c2c10a2217d44f051af891612542488f0d1e123c2c05388d8a34f0b2407584ab12ed459e77c81af066a03b40678f01059e01fc0398169022e3c1496683ab074a202c30592e322b24bd2466c119030a424230bcefd0c1645ca00ac1bb00ca0d4c0b4861721de1db497188292546054400680151fae3c448d88f09090e233493285eb237d43be1a987231e0e0f44042842f1e1218442124617837601941a980030012001401f81511df61e74957916b106617ac4668f090c2e3c447ebc48b058620b27cdc0671dfe02743b6887d1f273c1479fc1bb1dea06dc91c4ec380fe0572309c2c50c253a561298fd68a8b0f14243806906a61ea420d816910663bd42a2891d1dfa3bdc1608f05013643ba51ed1ff1df105661a98067042e3be42f5872b00a618ac78386b302b210ac78789332525248e12791d31df51b163628759837e3c12362c42f06a6125403482bd013a1e2443e878d246e1db441986c50eb217d477e916b0f823bec19a803f010e4b6477a8511233a40223acc09d057a1254362806906a64bdc946878d106610bc03f875924163bd496c8efd234e0582362c06906a64bdc946878d106610bc03f85eb119a482c00b8ef502c20cd411f92528bdf0b1c18084870946083c78593511062229c2f78eff057a1b0e31b86928bdf128c785935110661ddc2178353052241e477d803f010e3c1492c82c31dea06ec3b0447b9dfe07c41edc2bd1f35083e2f5820f1dfa0b1c3e083050602468c33c862506ce3c0a107c20f1c5617ac243835300d201fc2fa8f1109560b24358862f1e0a0afc9b480eb1dfe028c0fc80bf1ded0afe15f806d1dea06ec19d8f0312461bac77c83a902d20e94405880d255e459c3c4420f80fe085c77c8e951ee23c2c2519361250a3bf4164820e82b3085c77c8f711e16128c053807f02b23c0408693610d963bf4107c5f51e2105662f5815925d23bec1278efd012a491c06a92c282b3085c77c91cd02b2431c16886b30bd6085c77c8f711e16121c1a9806900d6084c2f7847b1dfe083c78885f522e63bf2107c0d509461b1432683db0e8a083c15682728bdf128c053848706a601a403f80eb0bde3bf42fa8f11059a3c1477f83ab210117be03f9015059e3bfc788809d04fa3cfa23dc09d04fa4b52237c47b0831048610b8ef901fa47340908159a5d23bea0aad28d05d101fe361807f02aa3c340ac8f0901ce10c4761440b890a497203fc1551e1a01fc2428f0b02b2076e9168f0880ff1b0c51e8ef902aa3c341a9807f1dfa102c04d8003001a3bdc0e38ef51e0a05a42f781da881701fc77e85e102b23c242378f110c1205547868353081601fc77e81ab26ca094c7808f030d964cca237c1551e1a0d4c0ac8f0900fe3bf403381ab01ce11bc160882d25c61c8c761c9031e0d28f60aa8f0d06a6102c03f8efd0356085c0e181c11c563bd477b90911e0a026c15f833b26ca1d9c1298f0308de3c044918f1086a703ec07f8352881717ac2058e2b02b23c2407380d31f264e72205c5eb02b23c240aa8f0d00fe3bf403381ab01ce28f49ce840107860f347858f07013e01044169373104a1acc1f38f030ba2102a51ec07f0f7f3bf42f0c2bf1e0905660aa8f0d00fe3bf403381ab090e178477a81c70396070c7828ef71e1e3be415f809b0b1e03fc43e884702b23b0c715478f88564f6a2f0c1551e1a121c03f8efd0356178477c80ff0f1e144478781c91e0a3bdc84882bf0676026c3b381690d851e3e0aa8f0d0bc23be424380ff0d5e1b0e0ac8e2a8bc30554786848700fe3bf410b81c1038a38ac77b8f0f1e0a03ec28888e688c3124c2308f0882ab055483e8e2a82ab05547824461892e123c92e415580fe3bf40d580e701a6039415f81551dea071c0e581c31dee3c3c77c809b01ee11842f08f010daa1b0c3c787b703be1634269478f80fe3bf403381ab226221f4785849709263c4492d8f088d870ea420b45e188c2055477a81c31df203dc0e38ef70136072c787807f1dfa06ac07380d304a60eac2f081df0b1a134c03f8efd057e019c0d586b30d9224f478891af0fd1178623081551dea070c77c80f7038e3bdc04d81cb1e1e01fc77e82bf00ce06ac3db87bd10fa1b0c24985eb0bc23c22230c1551dea070c77c80f7038e3bdc04d81cb1e1e01fc77e82bf095e019c0d580e71bce37a42378f111e061cac98c8f09092621f43f484611e02094c9a3893d0cca06540c992c088c31b2484e80e701a6134c3c791aa82ab039c069815508de05a478893211df1055603f8efd0676) (q (ReplayFast.packedGroup 6 0xeac77c474f84763c240338ef5004a00ac03f8483090e03ac786810f068e38ac46a8ef880f70fec19e8f11011a3bf40338ef5036a08ec78490c1023200cc07482cd1e0a3bfc19d837300f61f2c0bf848d0a563c2c3558454867b023477e80671dea0cf478083fb0e9d0cf63ee80e904763c240468efd00ce3bd40da811900fe0b1477f8f0503f20dcc19d89e111ca0cf478787c706a61e94786890f02fd1f7611d8f09011a3bf42fa80671dea1f743d580be8fbb019c77a808d1dfa1d3e3d5833c8e0b4d44785433d84763c2424a80671dea06d4860809b00ca1e3441992f7251a023477e85f502321d9c955823f2396005c0f98f0108363bec0408137a41238aa05fc23b1e12019c77a8119004a00ac03f80ed06a603ac786849d09323c3c3ef8f0a811b00c409b80bf07f6023478040bf826e0cf4018870505960b1c77f8f051e0202fc3e54705826e4962361c49d0b3a162a19ec23b1e12019c77a8025005600c403f8483092a124c2438f111e1e3c34167870526fe0934075810f22ce38aa09bc06702ea04dc018833d06a60fec7868f0125720b1c83e8417063a0d6c71583b701ee3be219ec60500ce05d409b8033003e00940158031067a3c0495c831d06360d6c8ec9380867b019c77a85eb1e0a182c78886050d86019411d8f09092a06d4860809b25ee229c3e58eff07420db419e89ec874308ec78480671dea026c0da811921824b842888f0f00ca4bdc9cf87250e9e0e823e5c23b1e12019c77a809b036a046486092e10a223c3c03292f7273e0dcc97e87250e9f0ea49d78ef88d8708ec7848f11092a019c77a81b5013601948608119006600c419a84c71e020fec1229079263a4bdc0748eff0f4a229c1b9817f0a561afc22a86c31e1508ee11d80671dea1d3c3d58efc8e9f18443a747ab86763c123d3c0671dea00ac03f81151e0a4d8419d8efc8e9f00cc212423b806610949e884a71e1e019c77a8483037a126c7868353023243042508f0b013e1d9c03292f7251a035c00f85eb240e38ac0b48f031df218443958efd0a4e1494174823d047616942738eff04a63bec28384f11e01181e30380868c97094c74a8607800e08da2d6d29505d1131e163803125dd04c697080bf866a092203dc7ab273e4ca43d392e503f20cec130823705b64bf2033c03300f63c4409887cb017e01ec78882cf1dfa019c1668eff003e03541648f0104ce4b5c19a807f02c10e1e0f68ef884cf094c9764067817e01ec78882cf1dfa019c0968ef71e0a0b3477f837303f20b2478083fb098e03a404d90c1023200cc3e392e525921e94416826702fe1234317864a826301ec7888131025e181a03dc4c7017e04b477b809b026204bc86085ad1e020b1c3a7807b210638ac7818387246a3c221c3cefd00ce01fc24a931d06a603dc7868ef9076e4b7203dc74f0f8e02fc2d68f01058e3bf4033812d1dee3c141628eff06e607e40978387098e026c86087dd263a1fbc78485f50096420c715807b154d1fbe05f80e900664e723a7c12d1dee02fc2d68f011e0a0b1477f8373058e3bf40fc84c701d2430408c803325921e94133817f0c5e18dc325c52b08aa3c2a2d6c5ad1dfa00c409781311e060d3412486158c1e42ca2d6c0bf01aa007c2d68253239638ac0488f088b5b00cc93083fb098e04b477b809b218202fc074803300fe48ec78485f5223e4aaa263c12d1dee06dc782433d8c5e1a4a05fc0bf1e090cde2518f0a83af120c08c8031095212ac2528f091e1e3c2c297896d0796497205fd0a91dfa019c0968ef7013604bc8608119006206dc0eb83510c2a4a8405f8483095212ac252878d1e123c3c78588450a5e25b41e583730e9e110a05fc1d7026204bc303802b004a01fc07586152542075c1a8812d1dee06dc8548efd026204bc08c80330062131c43880bf1e162104929922b1dfe14ac95f40bf8066075c4388351025a3bdc04d90c1036e42a477e8067025e04c4015802500fe03ac26392f72652185440692a1023200c46f3864b24a63bfc3a281f906e6218c13086fd017e05fc1c9833d066e16b4330885e8c97019c31787450dfa192c3f7487183ae0d440968ef7013643040db90a91dfa019c019812f026200ac012807f01d6131c3c688450c2a4a8408c80311e1e21c4785852f12da0dcc77f92530c5e110c1e587ca90e33bdc420845508a215942a5484180ce18bc32687ef9f0a3bfa263c4c71e1e124c3e5ca091e11131e5048f09090e3c34263848d1e15131e45284c70d2e3ab230ac1d706a204b477b81b721523bf4033809b026204bc86087890f96121c2428f091e16185420047cb806604bc09881d7025a3bdc0db809b218242a477e806706a21e24015802500fe120c07588711e1e1fbc3e580311e1a0d1c9bf810f1df23c0471583ab04a60bbc35988411e12123478588a50bd63a0c77f864d24a5229635886498c921d1437e487189263c24420c61514110d46012802b00fe03b41a980eb093e3c320ebc12d1dee06dc8548efd025e4304012802b006201fc788835101da0d4c0758f0d0936127424c8f091e1e3c2c2fa852f03ae22944209063126e1d3e31792531dfd075e1a98f0d093a3c3c24c8f0b0a5e0314438857b0b1a075c91e8ef886a33c443a7812d1dee026c86081b721523bf403387dd25ee229c946803306a23c3c52085f5084a) (ReplayFast.packedGroup 6 0x23624f807f047604dc78082b304ce3c0c0ab8ef907f61b2424f801700fe1cac269862b0b3a17ac3048f0f1e1211840d9808d0a220c6e0ae8ef484cf127c03f81d71dfa094c4918e2a84773bf40ebc2cf0c1626aa0abc1130d92127c6324155879a0a0209bc6c9093e04541648135a5fe133a070c1150e8619ec18040c5866a1b545268a111e0902fe00b8ec280f71844033d1bf048d00ae77c8e2b02d200ac0338f010d9a3c140388f09091a3c2c06280cb00de3bf407080d109060cec7398efb06020a7c3a1859b08b21342015c02d00fe00ac164937e805b005c016801d005e029c785848d1e121824506406780de019a015cef91c563c0403d848300fe03ac0158efd22ce02fa098c3491e0502fe78283ab1c5601ec0b480c5019620e477d860b220e10a4914407b859e019e77e802b91aa3c1200bc03304763c2403d8ef7026604d400b8483092a124c2468f111e1e3c2c2a3864908a9005e03d8ef700ce3bd48608119004a00ac03f80bf1e1e005c0aa81371e220e8425580eb02623c341a3938f021e3be47808e2b02d223ba098c13102ae3be2098c23b1e12478c09b8f11017e3c3c09882171c56019c77a90c100ca005c0aa81d707420cf49be4131826e3c440988efd017e3c3c012802b02ae3be410b8fdb1c56094c780415782aa02fc78781d7002e08ec78480671dea007c357874e826f055405f8f0f002e019c77a81311dfa075c860823b026e3c220aac01702623bf411d8f0900ce3bd4860815504ce04dc788415581d2005c0988efd04763c240338ef5023203041a983fb1e1a3c043d382c9058a055c7888eff0f3617d40aa4267802e04c477e80671dea430408c82cd1e0a3bfc0dd833b26ed04de2fa92b31e09005e0988efd017e3c3c11d8f0900fe005c1a983fb03ae3c3478080e90b3a1e9c16482c50b163c4477f85f505d243f4263401780ce3bd419e8f0504763c240338ef502623bf403290c102320cec13381371e220e84416931d0ece4b8c9728017081e105418d850b0c0e471c77d431b82623bf40338ef500ca046400f822d0eaa01dc3a7401780ce3bd486081190ece019441692e5258a04c477e823b1e124aac11f801703e6106c77d8081238d04de13381311dfa02fc787807b1dee08ec78480671dea019486080250bea0c6c41692ab258a4b948e5823f1e02005c0f9938f08363bec786842f026d0c6e11d8f0902623bf42fa867d017e3c3c03d8ef70066027404f81a71dfe3c2c251854708aa193c6ec426782623bf405f8f0f00f63bdc11d8f09006603a4133809d013e3bfc78582cd0a8e1154788864f0bea37640d3426786363c0406a81311dfa019c77a80652182007c41692e506a23c441668eff04ce4b5a1a8c23b1e1243042fa91cb04790c6e0988efd04763c240338ef500ca430416482c51e223bfc2fa809d25120ba2098c0bf1e1e019c77a8065218201fc18d80e905960b1c1678eff1e0a3c04788809d03760fec3c68845098e04c477c859f0b1504c618d8131017e3c3c1658eff059e3c4404e90c1058e3c041fd80671dea019478281bb0f1a2114263887d0f6e4bdc9cf80e900fe0eac1d2893a826302fc787831b05963bfc1678f11013a43041638f0107f6019c77a80651e0a06ec3c68845098e21f43db92f7273e03a408c803100fe0d4477c83ab02620e960dd858b0b1a077c0a783a4898f01ec77b823b1e1214ac2a389371e150d4618d82cb1dfe027486082c71e020fec0338ef500ca3c140dd878d108a0b3c78880e9017e3c3c03d8ef704763c242cf824d24363c2c2958936867b06ec782431b80f63bdc09a8033003e00940158031048a091c302831a849b128c8a341d7804a00ac03f80ed06a603ac24e8f0c817f075c77e80311e0a0cf412683fb1e020b1c05f85eb048d0936782835104763c2408c80671dea0cf4804879d10664abc0eb8efd037a144403d8ef702660194860803125c249940088eff083e0b2c2f5824d0e360d6a1a8c23b1e1204640338ef5067a40243ce8833255e075c77e81bd0a220194860835125c2499497d435180f63bdc09a83fb1e020b1c86785eb017d0cf60eb8efd098e3c041fd833500ce3bd40de823b1e1214440188249127609120ebc0671dea1eac19e8f0104763c240eb8f110bea0d440338ef5037a14448608119017e3d1c970435184763c240338ef502320b1477f8f05067616b480441d7867a3c040338ef5037a08ec784851121820464164835103ae0e8603d8ef7006600c404e809f1dfe0e84785433d803e0cf43a7d2471c55110e2fa91cb01190cf61fd80671dea06f411d8f090a2201ec77b90c1006600c4129808d0bea3c4419e809d013e3bfc78582cd0743129432682790306115219ec0671dea43040de823b1e12144408c81d78f564b82046ce8120ce107a03dc07b067a3c440468efd00ce3bd40da809b04763c248608119004a00ac03f82c906a2075c0759285022204547158ef91e1a05a424387ab0ecd075e19e8f1100ce3bd40da809b04763c2403290c109061294255849f0f1a3c2c7878f0d10660f2c2889239083101ee0338ef5011a3bf43d58f011e0a01ec1fd833d1e22023477e80671dea06d404d823b1e120194860803100fe1d3c98e92f711ce1f2c1d087a5107a4e7c2888eff06da3c3c0eb82790c5e193478583cb088614ac2c5859f074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c880856714720fe42f28fd084c703a40088e2b0bde3c3c3628eff20f247fc107c23b1df1005603380e923560c0478880111c561b54786842f06a61acc7de848300c6005c03f82631dfa083c77d8f03076e3be47828015036241e494c8eff21aa4b8c9324263802238ac217848305823c0c1db8ef91e0a06c43b08f0b09463c3c4a191771099083e8b5927d0c3641aa025c0e900961dc424180e9002238ac031801700fe09ec3a186d1052a0a7c77f8efb013a07d41288efd1e06481477c8f0501ee06c401682bb25ee4ae4994921f04c20d52062c2631e1e18dc19b404b80ce3c240088e2b018a3c3402591ab094a3c2c9a888330eee083c0a4404b89063c240088e2b00ce03147868353085e1d4c5238f1100963bf417a8f0b09463c3c36289fd1dfd0bd62418f0900ce004471580c51e1a10bc1a98a470ea63c440258efd087612b42fb85ee818b019c24180e901c6037403f808d0daa4dfc24c8f1106023c3c0628f0a841f00fc2d38efa818b09ec0628efd041e3bec3098eff0c6e22f2062c3cb05ea107c415882f2592203406292b920f211ea062c7592626031217ac01700fe0e82107c27b146207cc3e392c907b61d0c14a8efe829310bc8f4406780ce3bf42f5820f04ea3c442fa8f090802052478686d5128e47ec24d82ff081212ca0a4c20f04ea3c440338efd0bea3c242f584011e16124404f8071058200447158063002e01fc1a982f5058a4da40a482fd094e0a447878efb0e8609440f9803f082a20b494092e5046e3f7419a8419a5323be220ac1b31df2169450042f586a6083c13a8f1100ce3bf42fa8f090bd6100478580111c563bfc1788f771e0d0bc631b8491008210c41e38a1d182a17449e042758d96204a107c0671dfa17ac10786b30d961b5417a82f91e223c3416085f51e120d4c03f91af075200447158063082a10042538f0b1e1e027c78281bf0f121e34406881107461a3c84f836d0c5e09d477f420f8bd6083c8d592630c55083e0338efd05e2106478685eb0c561164784820f13c911662f5862b00fe10542538eb509523c4220ac071082a03aa20cc5eb00fe023478885f51e12126c46c8415805e4e72033c5eb058e45ac8b980671e1a1b5418082ab0cf2189a033c5eb22e63bfc03f84151e220b1c4d580671e12004471586c51e1e083c368841923463ef220cd16b18c61f0220ac2c7135603743e0806f234d0e867818511247e4a5a033c2c700cd0dc693d824686a3492494b42ed84fa0bb20acc7ad1e15048620a81848023048478880111e120a0401192468023048478890831e02431c83e8f0d06a6085c77c80bf1dea06bc03284870022421402992e91e0e3bec2158351105a4b141d083a51dfa093c0ac4351813a24cc77f824f0c2d004683e8f0d042e3be47b88f0b017e3bd400b80110a223c3c1a8809b124e3bda1a8c2171df202fc77a907d1e1a0d4c8418f01218e121c0d78065105a4b141a88a5907424ba477e824f1df50d4683e92251e19004610b8ef9017e3bd483e8f0d06a6420c78090c7090e06bc0089225234100468418f01218e02fc77a907d1e1a121c10b8ef9035e0d4c008922508dd04868418f0102423c2483e8f0d06e23bf48e583508243048404f9302824341f4786848b21063c0420c81211e1d106683e8f0d06a6122c05f8ef500ca420c78090c7042e3be40d786b70b1e1d7a1d2c48708564cda1b8c4872106014c1d08f011e0e4b14215884b20410d4678486b7042e3be41b88efd239217d477d8a3125ca1fb41a8437186e21fb496283a1890e0254029924701aa3c1c010842b078a091c2f5841a86e31adc10b8ef906a324f478243079e12035c77e83511df60c1c78891c5012a38aa1a8c2b300d20d4c24180d7002e01fc8e48f11094a12ac7858f0f013e0f2c91c875925ee21f4416928d0eda4b1420c9297066a181c95d8e2a860f0acc16884a51e1612ac7879239013e0d4c24191b51c5600fc7c4901d03663be201ccf11094a3c2c2558f0f24720f2c04f81f100d20d4c2418de71bd208ac0ff82071df63bfc158827d0eb24bdc41688ed26524b1481f8419083618e4287850910fe0dc4782402d9e0600e478082c70576027413391cd01ee0cd4037807f069a005477a8f0d005a0c1c8b1909101464e3c46c8e58805b0454163807f090646bc9b0802d1e2100e615d825d013a099c8e680f7066a01bc031801700fe0b441a882551e063bec95681ff09060e8401c8085074a3c1c02f84588073120c03780170072010478384599f723b94785848d1e110e861d5876d0742201c20ac36d0fb10e9621684611e123c3c30893ca8743005c03f876d100e4bf41aac1851ded0d4613391cd066a3c041fd801700fe3c141aa83511e060d341a783491dea4944466917086ab3c1477f80a31dee284c1b9892c86a3099c8e6833507f6005c1b683190fb2202c9cf92e3257a49441aa8ef484cf05a4924424b8f82044477c81151e1a08ee7818015866a0d341a783491dea00547824239822a1714074849906021f5c14a8658826f16fc2f4408d811a043c71581371e021b24781815704763bf412982b31df20fec00b807f049617ac3048f090e5618b41338579085a3c1c2f28efb03e608e494e876d215a05a418d4267802e1184787802b264e3bd2125c6c926663c0a11dc0d50c16092c1a691671de9) (ReplayFast.packedGroup 6 0x4c4400a82eb072e1a0443e4027804e4b4c784402780720b2c77f809d1e0a0b3c78882af00120fec0088e2b00c6125401680271e1639fc1e7845723ee18bc7fd83fd2382017c97b8efb265240fa013c03905963bfc1678f110c6e00b401384951e0a03a406d800907f60b44025807b1df6057c3f083ab0d66319477c407b8bca1bb475f8628809701bc0088e2b002e095477d8f0303fe1bb41a7804a805b00447158f07085a009c01c82cb1dfe0024168802d0dda4ac477d402d802238ac01c82cb1dfe3c140168ef91e061cac2d48526804f00e41678f11092a0b2c77f809d1e0a0abc07480db00de00241fd80111c5617ac30786050482031478580271e0e01041e2842d00f61f92013c0270d2a39fa062cf111dfe027416880111c5610ec31b83cb0cb201ec5b4842d1e0e031477d82a504fa2c52062c01700963c0a03dc5eb092a0fec0088e2b00c6005c03f82551df63c0c0258f07085a106c962815d105a06ec77a404b8646419201cc06f00120fec0088e2b00c601fc01c8f0d256a3c2c04f807b1e12012c24683cb04aa023477d8f031e22456441c834d06920d3c15b85eb0c0a3c1477a86fd037620b4962841b11c610b47878f0725061cac76a407b80723c34037807f093603ac017861127c9012e01c8f0d00de01fc21d804b1e1e127480a80eb1dfe0234788863700f612740088e2b09a64a0c49a407b811a1b3c32a894a809700e47868009011a3c443ac82b70796123404f83fb002238ac031801700fe20b4962804b11c60d4420f404b856e0fec04f80111c56018c3c688451c7a1fa43b6801700fe17ac8ac8efb215a012c77c82672531012e15b92dd07520bbc33f84408073002403d8f09007217ac3058f11002220ec715403980f63c2400482d1002238ac03f91591df600fc12a81490eea1fc49178247007226aa00ac2b105d900267808009002a3bf4163807a802b00547868f01001201c403f80c50096122c2428f111e160b2405380ea80cf3a44154404b9e02019c0258eff057200547868353002238ac0318f93013a20b497282e9066a005c03f80dd82623c12062c04b1dfe07e415c80111c56005478683531e020024033806301d2120c25384a109523c3c7858f110eb218dc04e878d25ee2044994868d07b61acc13d83008097004471580dd1e06094477d80151e1a0d4c780800900e2018c03f9369018a012c27884a7094212a435983b71e0e3c3c7858f111df23c14218809f058206c494940dd802a3c341a98f01001201c4033807f01c24da406e8483094e12842548efb1e1e3c2c78881f3013e0b043ac92ce81c3005478683531e0200240388067002238ac031807f1dfe027415c8e8325ca4a3407180e101d6120c25392f70eb23c3a070ceff014e25240708f0a81c73bfc04e8353002238ac03182c91e223c147c98fd681c3180c30486591e2218dc4a540dd802a3c34780800900e20044715807f26d2031427884a10d663c1c78580410862288a00acf010daa002424d808d1e2201fc03893691dfe0af4204894700ce1d0c22d846b1e163c1c2488637078e110442188a70d2500260338f09002a002404686d51e22133c20480dd01c212540088e2b058a3bfc3a1845b08d63c2c7838637085a11049b5841a81bb0f2c1e291c31e15009e22b84ce80130054784806700fe3c340048f0b004e3bfc052936926c23bf40368ef5002238ac19e85e10ec1009e7848067002238ac78680091e164d44418928d004e3bf415c82e901ba1d8404bc335237a3bd2013c25d1e12019c0088e2b1e1a00247859351105620f400a807f00de025c163843d03ae4d8432c90111e22028c15e8637126e3bdc3b0817d135100267848f0d090e00447158353002a018c00b807f014e4d8477e80270012038c77f82751e223c147c9926525ca23940acc33502630cec90e40e380fe1bac9b44009802a01fc05393611dfa3c242438353002238ac03180091e220b2407582bf1e09037624380111c560d4c0318f051f260cec93292e505d1002624380111c5610bc1a9806700c6005c03f82c1052a094477d8f03076e3be478281b1018a3bfc7cd9265258a4b9420d88e500120cd494c8084818b0b143c34027802a01fc05393611dfa3c347848067002238ac3658f1105820a541288efb1e06031417c9257004e006c0368f0504523bd419d861b06c6261a062c6cb1e223c343688743002238ac160829504a23bec0258eff0d8a3c3c217806700fe117c78385990a8a0e1a025c2c51d0900567848067002238ac074848300961d0400a80dd04ea105c1828f111e1a1acc0628efd012e468c17a860f01c63c2c2518f0f0d8a3bfc8e881310df9038e0088e2b085e0d4c9a892c5109612ea062c27b0906004471582c1052a094477d82911dfe1b140fc80c481bb00542418067002238ac11c8efd23da3be407b80dd1e1a038c78884ab094a098c7878f0b258a027c4be8f0481c7004471582c1052a094477d82911dfe3e4c362876102b103760088e2b23da3be407b848301d2038c06e8063002e01fc9bf849923a63c3c78581b3013e20b496288e306350a560088e2b06a623e2131c0111c56023425287051e1908e600a82f90e82019c24180e92346182c78882631e1a08e417a829514790bd683c927d05550a560088e2b01ee1d0400b807f0486099c3d48f0708d2)) (q (ReplayFast.packedGroup 6 0xc44631836320860eec1de835900b645b208bc55f027a1902071c0a7094643ea070d04f1fbe059c76840dd83923ba206dc6f30df60d6a065cfb10ca5031620785fe817f0394123409785f20eea048c5c5011b16fc31140878cea19ec267407f87de0fdc2828fa080f7197474b40798cf217a2027c0370b9a09bc016404b828639b4514402d88964d5a015c22302860cc200bc0b501aa04249268272802b157c2ae8da6802711dc23f81090169004624481bf10f9003e0278090801b03fc202400780b23ee2002c0050f7e003477c80050196001c06780111c5601fc78282b5259a3c04786823b0025003600280070222431c7804005800e001492f8005002200540038117001a3c2c00781da801b02fc77a80110922123c0064015800a003c784800701aa01fc08a91af08163c32007c0bf1dea001c0088487092a124c7868347001b3c440158f0e800b02fc77a800701da035c0088e2b00c63c140dd800f1e0204540888f0d1df205a40068efd067639cc0028efa801b003c780800d1e0a004e0088e2b24fa3bec01f8007049602fc77a81111df205a408a8f0d037603b403192b920f2082477f860f24ca4b8c877400f801a0044715800f04aa094c0168efb03fe3bf2007c00701da00447158063017e3bd478281bb001e20b497292af10fa1db400680d700263c1c00a8efd067642bc955864b011a17ac03c81490095005600680111c56005401f8efb03fe001c06a8244802b003405f8ef51e0a06ec0088e2b00c6001c076800f10fa1db40098f0701aa005c03f928125323be441c807b1df5004e0088e2b00820052007c00d1e0a02fc77a800701aa034400b809d013e000c0078eff1e16004c77d8201206e3c1c01680150eda4a7404388391df9021e19d8236805b001c06a80111c56094c1228efc802b001c07680111c56005c03f808701060d1c20c4013801a02fc77a8f05002238ac12a80131dfa0cec4944013a5e6003605f8ef51e0a06ec00380ed01a200447158017066a004c77e802d013a027c0068eff1e16081c04b8f07206e3bec00a8f0d068e045477c8f0102d2031200ac017013a3bfc103809f1e16001c06890371df6026c77b800d066a02fc77a80d7002212bc00a8f01022e01ec3b692a312063c248048f0f0193167c126407b800e035c03d40c582a24a448564097805a00340018335017e3bd40dd800701da004471580971e0204540888f0d1df210c40b491710109025e016809b1dee027477f800d066a02fc77a81bb000e0044715801700fe025c1a38ef902d205443cd939f0241025e0628829040e001c06a9173023e025a062c0111c5610c442391730c164084788402d866a02fc77a81bb000e03b406a80111c56018c43e882d0eda4b14957808d002a00b47808f07010e095477d8a0522b2025e78485eb0749023605f8ef5000e03b40088e2b00c6005c03f8f0d068e045477c8f0122ba1c9493a8ef6805b02fc77a81bb002238ac031800701da21f43b680d701a2033c00b84af002a3c0408b8f0306920d3c0168efb00f7488c7728f08805b07fc8324015800e00447158111041d004e19a80bf1dea3c140dd800701da035c0088e2b00c600548578e7304a63bec78081151e1a0016016887d105a1d9c3b692e5000a004c3918085047e3c1c21785eb009747e4784402d800e045478680bf1dea03b40088e2b013a003477f815109e248dc78387730e45005619a80bf1dea3c140dd800701da035c0088e2b02d23be41a381111e02094c00a8f0712063c24217804b0006003c9478e94802b01040438431203a1db4007929d046d00262f28626800f3e4c03d8f0d005a002400a8efd05660044715825307f6005c03f80071e0e01042188087203a1db4007929d046e0cd406e4007800e3c241e680071e1248ec0038f0909423c2c04f84250bd60232043c041086247a203dc0071e12021c03d8f0b013e025c046c08d1e09025e0038f090bd641c2046c02d0012005477e82b3002238ac12983fb002e01fc0ac92aa810f3c140df81b11e1e3be49e587f9241d01ee00381da805b4c1c78880071e12009e30490f8800f005c03f80270192001a013c087005a009c782402d802a3bf40168f0d00f60044715800904a60acc11e87cf1022021c0468f11002e01fc8e68ef902ba3bd40de8f0f2132483a043c01700fe001e0ae800680f717d403d4007805a3c34003807b811a3c42003c0070012005477e8ef5005a3c3415983fb092a110c2888f0f0b3a1fe490640079dea002400a8efd05660044715825307f6018c03d8f110bea125422181a7259e4aac43e8007029e44b203dc02d011a3c32016c4030012005477e82b3002238ac12983fb00fe4714183842f090e3c440168eff014a0b34075806d1dea0cf4475804b80c621f4416901d26fa1db497280070116053c11b402d805a3c1201cc53f030d00b600a8efd03f2027424380111c560024159825307f6018c00b807f1e7e20b49728159046d009e0dd8096802b00241fd80111c5600e415782cf05963c4477f8f05004e3c3424586b7005a3c2421780151df6475402585eb0d21012e0048039059e009c1688f030e5618a431586710dad00b60138f0d00720b2c77f82cf1e2203a400483fb002238ac77286111e0e10041788f0a802b0274031803f04aa09f40fa80870eda1dd497587f1207e) (q (ReplayFast.packedGroup 6 0x6447d647a7800a063c7a147a589162602144c7e705111e4e26e84448a87150c2518ea28c6f18dc963478f85b60b9c60547898e021c0c6d44787890a12e498480ae89d7476428344e989d613a401b44a1894243323bacc7f1a2a0e5466747719f32051236bcba116320b845ac460589161adc25f44c988e62372151c4c90dad099667081d91aa9091605288f483f3026c3c9417f8abe35d20bbc48b146d0386196831724d63eec3b88fbb1fbe413c032811b0f0e05dc05081050f1e45fc9358333065a015c3c48e3b0df2080c18b827b052e0a8c30291652136027415881b50eea3b4407080f9232207e41b9914100de1bb412285eb059e46a4329817f263a1254248919f245a46920bfd2c90f4a09940bf86370a5646949209037233e465c24a87a88f1f05dc982833282ef3d9c7ef87871f76065c84d817702660cb23c4c0570f1202d23c3cfdf21be3eec199832d03363d9c05080570f1202dc30287868f13041486f80d31fbe0cb41cf8787831e426a302d18d0c0a037c2b285ef1f3d1dd608192ba810700f407b816b01051dc62ba909b0ee2063c7ef477182c6070c86f4767813a0ac441642bf92ee0d8c15f476193de15744504759872246023a9c71b0dc5186614886188e9f22648a4434986920ec239dc1d51fc91c960ec817b0d8910861ca842121cd1c8e32a8705a4de439a375c7011e391b1e0e481888d8b0e543fd86548d831a8c3eb469381ea1a4a163c4b514310a961239173058e0a9235fc55919f91abe2af817b09b60de681a83788d5b03f417590d103bd1a6e07792ca8d271214973468f8aba38e2346c55d19891a0607880ae8cab0e541bc464fa31a49540c2464b8abe454a240d07b09011926639865f18f518e631c8af90cbe2bf231cc6630cba2bda311c5051a06074c578461795e6076455e461393c63732307c8010a91181e35186be852b0a542a746058266062a301c6651d65100e2e284028bff155c8b745f78926482a2f7c44722ad0a2633082888bc33a4477545d5813a44222e6c48b204116e62468e2e8b5b121c3c745a78cf649a21f5c56b07d5023e339808e8b3703bc85242f985f241822c9c03b21e516463348ff88847158c211435d821244aa017c02f12810866100821880c310ac030431d863a0d72179c67505e5162e37f89a28b0f199436045798e2a28922a2c6651d8114fe2b28db28a7b19a434d45398b12395a289c49b070d11f691683ad08f903762a380dc8a1f016c93840398392049c01c450b859a19347a04509a00e467a282c1d503b22aea26ac4d524f113f62b5921089e30e5423044d1913a12d443b92c11d561642263c5af0b721d42259c667201912b62c3909489431adc871447b8e56437a237c7c31cbe4c3a235c711081e3fda230c30b1325117e381864088b31c6c51c8319196111162ac817b1d75110e85b8720822f1c0c08b443d8726199445f443387223fb220cc391117d0bbe2af813d05dd105e2b48e48882b138c73693908817160472144098cca3a9a203c88310a6175439c8fe2880b411c76444038d461f5c32c866f1215100638087031a590fee1128fae870f16a48c1430780ba457a0f6c11103d901de1d0872b17ba2e949198bbb06161cc4183807717b604e41c384d90e22188430f8be317ca16bc45c885909e62f641f9c55327bd0cfe85e903302d23a92183c30714ea0e845e58be916120bfc173833e87430d94851433f97ba2e943c28f20860f01dc1b4923317ba1484183865b0e8615a45ec430797761cc45ed84d902720e1c29e838d0c8101de09c838712ba256c0a18a751e52196c3a0807717960da4631923306562e943c2851d09f62eec37a8f9f17ba053c5f08731071a07542ae833f17d20e84186891117be15bc183844708450cfe5d2861f16122f9480d900480ef3ca403b867317b101de5f483a90a3a07a453a81d307223ca432d8b0912fe0bfc173807706ca433203bca7503a60b9c1da88190eca205c3fb8ba512b22f743c2814f204e399c80b825100ee4bc419f88b70d7a3c5c161839b08650f6e0bd838d03a60e54203880306f10e862038f9514850e5e0f48e4e826f19ac37d84e509ce47cc09b84fd06610e1e3808be30e062f6c1a98bd886ab053c6f843538cee4f8a1a8c17b06f10d3e436886711b621dc0ce8592869b156c381873120610d269368340868f0afc3a5433d83b222da19bc66b026d0c6e398830b11750c1e25a8bd885fb121c25d42f580ca018c0b842f19e4e35ca177c4d908890bb63638742802f16fc0168677026e254c1008057052e005a174c60b20b50b2e38c85830d5a1d1a15fc3bd07763f6c3a442b987260e345e442b38e06389214ac185031607242a4426f84de2dd2148c3d9247509f60108031028909d602e93ce84df144c5b742678d2e27c2130c7190e9507e60fc93eb04c1098e12f807a849b22fc37285d284973a3444a8eee848319d46d8423f8a72089403c423d824e061a11dc1050473015405b407f844a1d0403f8eb9066108de32b82ab094a27ea107c66d20dd07f601a827104ee0b340fe42099d7a45fc2189178840f00c400f822883ff19bc13582aa83eb44043a141f38ce647920edc65f1e25075e34b8748834f0e540e9853a82fb1c4439d415f87e60ce20acc6e523d505468348c628263074c4d641218e4e05b43d088d0823f) (ReplayFast.packedGroup 6 0x13c21b885710aa221c85d8c9b17ca0e2c45f40918122498c322874281232bd402792b71a36349c6478d1717b2347c69087070aae0e2c259404f809e04ec04889e50b02148209dc72d0276013c04883210302357c38c869d03a2147a0c0c72d0276359c0c08cdf01221b7c1c1856f0b02354c77688791fa90e0e396813b1ace013c698818119be202c39a86e712ee30f48ee88c9119e214c3e984f302720e0c6ac8313145228bc1098be71dbe2da21c1c13910161ccc3ee8e548643013c04883210b02147a190c26102761cb46b3818119be02446af927711a221ec190856f0b023f546a94321809e147c048880b0ac21d2c3a686f30dea15242be837e8277013c09d851e849b006c274904b006d04ee04885610b02202c3a18f570c8a1d32027c0910b06006c04884e30ac60e0c2838a1b10161cb402784291f920c8409d8d670e26177437e413b8e5a2b3c0c08cdf13b202441c187350dd21b9c36f87330e6e162c39087a30ed2231c126885d0e361c6461e8d3d1abe053c4c9839b03a605b428c83450a3605c41cc813b092608c43e7901c88531cb46ac872d159e024427185630706141c1f0818110161b7c39986e51452084c2ec8887119e1c846b3851d1d7e14e42828d3d187a05840f4853a809f02442b18f55101602442718a1b0ac60e0c283804f079e108c2c085270e2610a2027c01b07fa417c0c1804e8b07012c405424d8ac6286c271801b1192220c465850707c2202c39a872d0e661b6439b824d1ab23f241fb85dd06421bf21c1c0911016012c04883830a3a202c2b185390e26286c27183130dfa05040c081e90e5a05742c88acf1a7a14146f9814f187a0d947e143838272024427181810b06149c82e81750bc21cd439687330e6e0e0a2f0c0910ac61d0c2c086430e99160e04885830845164600d87c88a0b14146a945838b02149a214c31307a10e0e66f8d67159e074c3d842a3901a2d6a136c6a31f1d07462c0874681231cbc3968d490122352c334826d03a2202c0eb93ad0dea1bc41c080dd0ca1024613692630d6609b439781d11a86060466b872d1a92202c36f8d4d0e42234c40e80910a6e2f7c0ec875684db1cbc13682a31a9909b6397872d04da3522151c2a30e5e1cb46a486971a961aac0e88d430302335c405842901a607140e4838304d62f7c18182e103b238121c1c383101510a60e88f2285471cbc3968d490d2e352c33e89e50b0635320e8c72f0e5a35242f087131a9a0744136c67d0d2e160c6a541d18bc21bd4397872d1a92202c0e8826d06fd074600d872f0e5a352440585e10de214dc5ef818119ae1c4c6a6871b186a1c646a3858d1392271c4e586df0e66365c3a6858501d603b40e882e10ec6160c76682c307361a1490141d18036365c39789cb0e9a161407580ed0bc21c64213872d1a921bc46a3871b186a16340c08cd71392271c6a586690b223b64151842922062d841188e191c2a380c7098e17092a0744161875e8ec71b7c39b876290271aac3a445e18e5e17846a688130b3e279206fc0df0ead204e39785e11a9a1cbc563872f0302335c0e988118e5638222f0c72f0e5a35242f081d71a9517867b585838dbe1cbc0c08cd70e66110c1738b608303006c405872d0dbe1ccc3978e91030220442c085850b0635242f08d4d10261d240eb867d0d56352c075844303c621aa409c01b030220442c085e10e5e1cb46a485830b0a202c74886f50e320dfc13680eb03c60efc92b862a8bc3006c2f0880a9023006c40585e10a4d19ce00d85e08303202c4f287350e5e19cc40881811a5235341a1813d158d19ce4f2852683031d2c37982610e9a237c7138183030215842a4867303e9204640582610e9a237c713872d0e5e159c3a186451a92108c339c9e70ce61502405c7310e5a32743978c9510162036336926890171cc4647453b829e37ca06fc8190eca180a068c6a3130501be1c885591d7501b6339921280d7160466c40299f6a0572012c5c50cde19644858df6803701ac037836900522714035801b00de037c068851d03ce0ef200dc06f004a006c6db8521005224144e1897309b2053c29d89c3120a01b4012801b0b4a05143a18fbb027a196c4ca8deb071a045a3f8c5b514591fbe1e283e4873b13bc0a243438dbe1b9c6c3407189b2117a037c93113be3a8401487f112e601bc4f991dd1192214c05689c480df00a4038806f068501c6014807106874f8c4df4071805219ec4df406f8cb600a43f889730e1601c40378f7f0686276c8ee82df119e110c449867d0c5a19ac4eb8ef31bba27521a1c0290ce219a44e88e5b13ad0d063f78330837f0e34222414b829606fc1a1422f861608bc1ce8340900f15b43a147fb8ac628ea035c06b0e561fea401c5e30e851fc6188806f00da1fc2400c67f0c051fee037806d06d60c443f8c71b06c11fbe37d85068fdb19748f847e58e0e197433f84428fc3030404247df876a381499847dd842628a23ecc3890ca91f3e07b80f91bbd14ee0a28a0a880b0cec202406b8f9e26bc037806d00d600a44ef88731d420e440e9833f2032317c4b9833b0a751f3e4a78ea101be034428e915503ca282a3e5c65f1e3d16de33e8982898f16dc263437d8dfa0df486447c78ae21e4a3e0c6510cae0b3486447bf8e5644323d6d08913c91eae1ca8e8d244e49da3d3c7a7032e)))) (q (q (ReplayFast.packedGroup 6 0x157c09e84f310ae221c22c85692422187c5e58cdd0f862d1a22cccd106cf0d9c012811705f207cc68c861f03e6157c286856f0b02156c1b284588ab72b047c58c2e8a1b13641898e4312ee19f434b8b5b1a4230bc69185af0f96223c7774367804a0be42af8acb027a074c1b38d388817226444743679fc6216c3d1816d028e053c1598c3885f3045c0f98ac11a4e0bbc68c41178802045c6998d2d05f234ac2ae866319a60d9c56142f9822e34cc6968cd308020be45618d330cc60d9c2a985590e8634a468b866d08164844698867d0a1a2f6a1b3c391009e227440a868f16b90be66698d350cc60be42a985590e8634a468b866d0b024844698897717b630c4170870b0fca110c2db8d2e85f30e4417c42b386261c4c7ba4117804a100429282b319b633842c58cd9155e075409e855b0cc6013c66883670bc2045c46d879909ae136c3d9856f19ae06942b28e3e86cf2abc66881d5027a198c33d85a7168e335c4cd885710b6214c44387650f4621dc93c856f1c8619f435e836702e6337c12a826d21ba33722c5c2b319b62abc2af813d0b2a2f2c66891e50cda335466f8fe310ae221c2c591748b2b479c668458b842a2d1a178c5951dba4b02159c58b0abe149401284010caa356c6aa826515a20e44189813d05660bc42ec863d0c7d0bc609e839106261c4c027876120ae045c0ba856f09ae136c1c28e430dfa352c2d389128567013c32082f10565195632a86630b16157c0128401009e0e4444e88150d5e2b2452c81d9147d1abe02781d3027a1d640ba85ec8d3b0c4c88589e48cab009456583130d3a428432e8d590c7b09ac1bf458b804a162c5688d3f027a074c2af83911fc6216c3d187b5034a05d40b68a39029e30fa2c5c6af004a10042c58569242219542af8663009e1cfc3f3889d102a0c4c3608a75158a0b843ab84d90c791b06331804f113a205446d885903a604f43ab8fe317b9162e35786630802157c2c58ac1027a21547f18d188d5f2b2c34e865b23ca347a34ec391009e3cf440a8b650d1f0b9c342c39103a60ed232ad2110bc119161b58fba8c83198c692463f8cbe198c6b2463d8c8204e40cd8eaf066117861c8839317951766333866317d116462c089668b17013c20c8cd0841f15740ec903082771a5c09d820e8b07199c5ec457d8cbe348a299c4af23ad14362868b5c804b14842928533004914d62c085348a870b9c5b1453b8caa0e540ca83b08a7319f48a44535a72e259a299c58113c914661c88f3c888b3dec77387c2870716bc1c14025804a14821ecc5af06161c3c11889a11dba21fa1cdcd510e4a30ea1c1c30b0e1e4dc432a43778dea075a08fd0e90e91009608f81f300490666333865f17cd060600d89dd1dd5047e29281810332006c1b48713023e01441a3434f80363baa0ccc0250cf6479429041938ae206644cd873d10a2064c7a2419983320d3c45a41818a4a06046998cd31a5a198c0128c91071a34a4200838317b615641bb8cd287070e34027867b0e86154c2b488c311b634ac0bd92df0f66461c32a81391d7e30c20c0c525004a10040c0838286ef013c78a434d8cda1b020c0c38d069a06046a28d4b19ae2f7c331804f0abe3c520c0c38d009e136c2ab83d9088a33845f48667073630fc185839506ee35940bd86af0caa15bc3ff910f1ac216bc0c0439b86ca155c26d804f0736117a1ecc557071a013c6ad8cdb17c6428478a434d871a19ec8f283d91a8a352c66b8d430cc60d32282cc3509670e5434743d98cf647941ec84451aaa1cec568444589b60e3402786631d6e11121a6c1d906990f666a7873b15950e0e64c8c95193e32043318557009e0e4444e881507063c545dd4383872219ec8f28c9703b228fc59a43678eca198c44b86bc86370b9c5b242f9809e3782012c01b080200941c1871307b2100c6918d1b1382323c68b8d1f05f20d9c61742f989b6141418d85b10e1e3b4c17c436786ce0d1a1ecc383004a100468d8c8f1a2e347c66884db0aae100c691865f0966141432f855707b10a263e1821505b60a2444544b399a2323c61784b30a0b187c69044b3871210a618588d688071c4c0eb43d98712013c45f88851ffa084c1d0439b827249aa1c1c2bf00490c6e4e0830b012230ba17cc04f11461d7444d88810c7a45d412e825f04260be45ec42bf8ff218a20c0c70f114504ee37881d6804b100401285150276346c6478d231a2e347c2ab84db0302334415f831a8643136c2ab813d02f6266c42888650a6a15bc130431b809e37ec1098369066604e432042bf871a323a0c0c4011a2e0e2402784db0aae190409e8ac08277009428a84011a36349c6478d231a2e347c027855709b625942d889c1071233440488c2f0e160c6c31f409180361c6c15f402581221bcc37b86fb0c5a04ec313910f0d461b04201802507b2129c2bc413b8de63a8c2a193fc8123024409d862681232bd404885530802013c68d8d27191e349468b8d1f1a42136c38386630b5e403438385530712334493b8d87119204e418d9043185d0246200804f012210ec31687131d36113c1ee86fd061204ec68d8d171a3e348426d85570b5e1d0c3218e4313e215bc6178e630a6504ee3519262812310040488961256e346c6478d251a2e2f6468f8d210cca155c1c5813b1a3e1994200804f1182221c3e1826e8277) (q (ReplayFast.packedGroup 6 0x906012806b04ca11bc120845a8a671c040278b63231e2da42ae865f061914162c489e4873705ec1cd83d90705116e22d84e10ad6323c28285011d7d14163808769009e187c201857d0a66335c2828d428a6715f41cd817b0e020e0c1ec853287370e6c66e43d982f61c04027872307b2137466a4533809e30dc2ec879318650e0e380804f168e2c7c5af8b6709ba0e0a237c02500d639bc68f445b8ace13821b3c57109ba2682132c2bf00d5060632d806b004a3f149f181810b060d9c2be4181804a196c9f18d1e80d70094035862d04ca06042a983350e2619cc1b4851d0f6a48440dfc051068d0606035862d030206fc012806b0c5a1c4c1b4845b08de14cc50d83468a670e34380851d009e14cc5628ac70f8e2b22299c38d06d21474027853303aa16aa299c713139e0d1a237c62d00d60da43398713132e0d1a22dc62d00d60da438989d3068d0c6e0bd886884cb0094035862d0e260da40488975068d02464bb8f390121076e8768748837f009432d93e30e6d01ae01281bf19b63384035851d155e33640ea855d03b6198c380804f2061076e2f084fd19a101ae670852719c61c9c46488990cc6013c2c68cd50e12076c806855919ae3344271806b0846259c21d8cdf123218ec2db8cdc83b7159c2f0921119a106fe01281bf0636116c2a1851d0e02013c1c881db04ca1ba46aa41db87221c4c02786b9139e2b240ed85530f6a15649088d4309c60c4c02586fd0702060c1e9846e83b7074c33183910e02013c44e88150eae498c4f28be10cfa41b46a98ecf03b5116e293839106360094027856708b635a469f86e123c2232444c891b201a15646a58d250b02138c2c884230e9a14e46b2445b837e0c6c22d8559004a14d4299872715a635346938beb03a61604271859101be359c33e867f1306358a299c8cf11a61d9440e8541039e074c5638a750a660bda2a0c75717be160439e45358ab2159c9088d1b0b02138c82e842304c2237c2a0874c88b7198c012856707221c040278de1113a2b4c40a81d30eae2fac9088d2686ab1c641e986fc863706fc0128d5b06361d641aa873709fa42821aac0250a3a353c56581d31a720e4402786e91c0e1a741b2816106aa30e218dc45b07220c6a22dcd5d0722356c01285671a722b2c38481d31bbe0b845f192111a3d06fe012804f0ed218b428e81bf19b633845578cd90e02198c0ea86e8837f009431681bf0eba14d422d45d9986615c461a45358e0214743b4804f0a6a09946aa86e90a87196c9f186408a6b1c0428e8769009e198c35c8ac903a614d42a987b50a8648442ec46b983b215742d54619959234dc61b81d31ea5176617f90cc8b573adc3cc445b804a356c68f856b08b64844850445b804a18b428e8d4f03b21d740df8e070aba356c3b48534837f116c1b281be8a6b013c46d889d10f622bc93189e50cfa15bc35e8fd50a8506fe0df85268637013c6ae8d5b19b6353c39381d90aba234446986b912c906fe22d871b0ed21d7402781bf19b6338467187010cc637843938559119e335c3b282f703a212bc35d41bf804a159c38d8769063614d40df85d9242219020dfc7010ace1c6c0df85590b562b4c5608ac70e4e1604271859103a223242118acf0cfa1d3a2d5c1d30e961d242c0867d1a96346c06f921117bd06fe02789651a821d2c2b785811a9a13740df45358e02013c64f8ca11bc21b8c3b1431b9aba356c69c8acb0e12074c18d8dde88b71cac22d852688c3157464b445b8c3200942b592110ed21d743d987010f621764230845b1902338c60f85591192335c44c85810a6a108c66f843b04be22b222dc76908c215ac90887b108b616043b187c306160e543e482e122fa0e54027876b075e097c40a903b1a91116e2b585ab095e1f2c22d87428f971d8c3e1830b072a3c6c3e4cd691a7e37b456847c38ab230d23b1c5591929118602788bf12ca1fdc6508ad31a8231043b184608f671da464c8d5d19b62b2c0d38c388c3300941b5851d0c321c0439b87b30f6b157468e47b38ed2334461787b3072a323a3d9c04f113a20541d891f504ca0b9c8c747b18ed22eec5e58beb174a069c53a476987220e3464047639942338c1ca8c408ebb009431687598a3a07a239ed2010e951cee06b80e703c91cde3208d1e85073c6481482832079116e2c082f708b6108a39ac18d0b0b16143a547258a3a0092372cbe1174a2f742258a748c33326466d8d4f0c3230e469c8acb08970e540ee8a4508c10d36225834c8c3332641c48cda89d700a41b041178dee1bec30c4025804a045c3398524880309f419842f9830e08f41038a28822f0be466984eb1a561b9469681170802013c1c881d9080634c432f86e99d6e415a373c5991c851b9629484eb822e0be40f98d1688df35445b18ac917c2074c23742f985f2148200dc01b09d5091600d824489d3006c274450f8036143a09bc01b026d0d1e00d834680ff006c03f423f803608fa071c01b01c50f4e00d83d2800f006c00346d980363a4a360c01b1d391abe00d902a8cab006c7ed463f80363ee231ec01b1f3d130600d84c08b2b006c7d0402f803600ba2c5c01b2205156e00d8dfe8a1b006c92b4459803647ca075c01b01d500de00d8036870b006c8ec43678d2e14dc13586f90de24fb41c280dd0e8d0be61b38cd509b2336c17c8117155e) (ReplayFast.packedGroup 6 0x2192434c22507f61da46dd48659442218e11283fb10bf36ec282c50506552176195805d0c7a0fbc9ee484183f62c2a41cc51915cd14ee385872111a6207446487fd24660e44555853b2049203638f862c85570aac6f182ac8fab1c7c316823f8e161c84469881d11921ff4396871f06d61f540f6884110360e4441c8851101a08fc330930f1d8e40940e78a9b0ab2105c2c08aa0901b1c2c39088d3103a231c3f988cf1126074c987861b101921463388fc5106120e61c8872d107207cc58548418e3e0dac3ea81ed0e161cb4420883b10a229cc55886611c95214642087d50e161c8440d88c910a607ec4c2856119ca17fc67348418faa45a440d483b856620c618992331f7620c41c048398cc240942a989849063089c09d41ed944208941fd8dbb24660cac28281ec85a30fbc31e424fa1620b4412782a720f242f240dc71f0a4d20364068a7b178613c45fc480d8b6a08c487385fd1776103c5df480ba1121d2a3f8c71f06d648cc7dd805b09be3d5a0f6cfaf080207b49ee47dd828a049c2f647d7872204c23eac71f057d1f3e33a8fbb1e52148a3e5d0791ead1f262b084e08f8f05cc73880fb26e51f0e2b584e08f6b15744b246e58a82169c3724343827a157c1a18f3c8f67198432e8bd4815702ac55a437193123f2c1b8840c8347084c18981f314520e040d18ba6847f07cc53b407992d608fc03c86f900551eae6f78a0f19fd057e37d815e88970e24225472387121c8a302c1010c091b7e38387aa82b31b7c0ac47898dea1b8a261c663217501b6261806c8bdf15942f744e58dfe1e221f5c4e507d508de11b865284971c3c12547b180c64a023ccc55d205d069e1c481a68e670c448dd4177856e05da030c0f500c1056639981588f2703f4933400d8366003209fc66f027d04de8a8813680ff288403f423f944208fa36cce910db11b0674886c08ed71c343f846498c92198c32e8c708ed301749ee47638f0a3f9c3c14761871e0e24538473d87221cf23aec39314e51d661c98ba28e9f0e34606473d871a2a5a39bc39107262f4a392c391071a322208bc6f3022d1bc61f186f118851c264b283431b351bc656a814f1ad50f4e1f18ad484831c6412041a3850e04e40ba81a284830f4c12046e98aba368a372c55f0ab2313a370c6fb07d6057a35dc55d175d057e18a803702be18f235ccd95029e2b92353cf3d17511a962ae8d828d43139401b469d871a0e4c582469584421002327c30b2241190632d93e30a2918ee20986fc8c33157c2ac8d6c8c1f157c6b845e18aba31a22ecc55f0aba36922dbc3bd07763f849b145ab8e621cb45a04591a01a14ce38385328b13157462245858abe2a222c1c55f183915f62ae8b728aab15545d8865f17651556330866718e1153e18992331e820dfa2a1c32b065a081c7954401862a10022a0c55f188514e62ae855f1b3d14d62af855d16f914ce384870b18b511be2b086f108dd14161f78315006d09862c08260895b006c2b3852688df1bdc2c0860f03a102267fd80890d52113a0ccc71b202245cc0cc44618e621cb4644445b8d4227c2222c66517d90f66274854887372bf43308a7e86e317041b84383973a2c5a065d17301950dc62e1803686331c6c2c242f38ae20e4482b42b387220e341c98bb8852b00d4011822881b7036c1b8415198c60544114428986224c2a132c295024e153a120c3850df9083e27d86fc83db0154179402f804600ba0ebc91d0bd900de0a18141006d066618c8381123a0d8209dc127028901de35286a701d501ae88c87d6804b009413280770122099403b867300d601dc73e834f04c901de132813b00ee06064bb82b3217e17b203bc02500d604ec13281d70a3a158c27085e11436138c3898f630626012c20a89eb1cde060437e8331070207a44b581390f0a01dc0ba83d31a3e1c040cc8b4719b23e0c557821503aa404a0ccc04f0ec206620ebc1d702760994189869d05f20e020ebc26502761a74132806b004a13842b38f22833335445b18d37186e2b24118814f1b3104ee01282650e2604ec0cc8505048210541b28311143e05040ae835a83330994035845b08de09043b4861f080606646408cd519ae33745a38cd9088a2f2a0ccc1990e02013c0eb81ed041e0a220f6c04f16c62d845af918f0ae2415a0ebc701009e325c59a8bbb153211843338e52827711bc12082650e2601ac012838309c6141420a81610c3e406c09d8cdd168e30647c18bcb04620854811413b804a01ac13287130706187c120846f08b6141420a81ed0e9615bc380876903ae04ec0cc85330a720a265f08d510512354a0ebc06b04ca1c4c22d8025070614140eb824108de160c0b084ad0ac6138c3808769009e07a4327854f1c8e241c37e8325041e18620f6c1611902325c6078b3517762a64649821505b607740a7901303da409a1c1c26508b611bc120806b0ed214d43fc838319ae0e6c60c43838ed214d438087f90706100c0cc83d90a7339ec16d86e487b335446a183d9186d14d6380804f1902325c6078b3517763254333821505b6155439f87d5239e1fe464d438396c205ec1c1446f848201ac3b4826519b632645f18b6505b6116c6a7846f18722b2c0ee83b5103621ec1b281e924f243342b786cb1c8511be16d8395075e1dac40b825d04be1fdc6ac90e70d2a355a22dc72504c9))) (q (ReplayFast.packedGroup 6 0x1c9c469881d02422ecc98781dd015231aa090c06d01562a445968c290e4e234c40e871f06d61a141738c7b03da0afa055c06d0e3e0dac385872111a620740558abb14d2048453e82db1d320e5455487cb0a9e3d5c2f682c5203e1532090c06d01562aec534870b0e42234c40e88c90ffa0e440908aa9072a1f647ce83af02f6188c1738aeb0f922bf2090c06d01561c7c1b5812115ca157c7dd813902fa2ba2090c06d01561c7c1b5891f0e161c844648883062648cc7dd802b0426089410e814115ee04842b3891b1ffa090457d41218e3e0dac919821300da02ac1128af702b22aec1c8813115e218e43da40ab8e161c84469881d00da1c7c1b580ab02421f5c1ca81710fe2052c418417182e239145e2414b81561c7c1b587f1103648cc7dd854f0bda050407285e303e90486036812119120c2c0558bd316aa1c2c39088c70fe61c7c1b58f81068a08ac1188d0d0ff21c6440582ff1a220b7c2a6412180da2d5405587370e161c844648bd30f5e1c7c1b583131f760e0409c8175203e04840a5885105fe34447c082df2081052e3118d030aba0692090c7f101571c2c39088d3103a01b409080ab02e206540a5899f034e07cc6524195834e1a3c6654171834e2d020a5c71f06d601b409080ab07221c2c39088d3103a234443d87a10d6619d47e2862303d23e7417a89ad076a2d044d38cc107320b9412792e90aba1354743859700220204244934e81571c7c1b592331f76088c05587dc82630dac3e740ab8e3e0dac7dd9233044a02ac40641218e161c84464885300da1c7c1b5812108c21c94644813113761c7c0a588631a11052e3858721118e1fcc5aa822f0616052c68886630f6a340c8f38ce882971c2c39089b9137626dc5aa88d110f61e8435986751f8a188c681855d09aa165c0a5848919d21f1c09c86e106590486036870b0e4223244298121026333c40568cf6824301b4385872111921c7c1b59233044a3424111821d04263eec18989bb110605040558d1121ba090468640ab8cea3ca2036c72d015601b45418a530e4e232446987e3103a0484537838f0cc20b6c98784b712ca2a3c2c281a1150e0a3c1098370824302ac0368a830e4e234c40e88cb14a61cb437f8121152619741738647095e0e4420c87b5076a156454681cf05ee2a2a090c0ab00da2a0c38f836b072204840f68a8e824319d4396865f12ca1ed42c28fc5151901b6055812102e21c9c469881d00da04c4722868f176901b60b8872711a6207405581210e3e0dac03681951c8a02ac09081710e3e0dac03681950e4e23443d081d3174e06745d482ef175506764aa856b07e20dc41138221003604e40b9808117490656338872711920e443968b030cc206547e2819c80db1c9c469881d0aaa067c72283910e5a259439388d3103a23243d788830d762ec435381d30d0a15642d88f5d12f22e9c5d683e1034601b427187fb24fe3eac82e419f8e4e23241c8872d033d05c609080ab0e5a2c745d187590cc21ed461181711856259416f87e50ab2309c1308c2082e302ac09087590e5a2c745d186610f6a308c25b8c2512ca19c47e2858282631c9c4678765165e2c0c30188010cfa3b5c59541218e3e0dac090822507f636ec510885c824305c439388c901561cb438f836b0722048432481310352067e0cf819c83531c9c469881d0d0a0b9c8f38c4a833f1cb44b2892b165216c47ae855904262c845929233065617bc0af41318e5a259439388d3103a1c7c1b581e903a616241da867b033d0486055817107221c9c46887a11192214c3d7827b0e5a074437289650cbe314c0e98131027a0bbc09081730352048c17187db1189074633a81710e4e234c40e80ab0e3e0dac7e281e903a60e441da819f0cbe1f0c623419f8e5a25940ca85e11e6e093a0cec519164506563da8b2682e302ac396871f06d61bfc4b8817118561c9c32e88c911060654919832b0e9e30344b28aed183630842f7815f0b050656109822522ea30920b8c0ab0cea05c48f28c1a82e302ac38f836b03da309432f872d18461ed43e7874e81571cb438f836b0dfe1c2c39088d31196207411f87d502e2219417f80ab033a19741c884190f6a074417383b5032a06840cf90931eb23f3c80f927f0a9a1f2c7d541d194c607ec52d419d8e161c84469881d11921f8c5358a7f07360b6c98790cb107206742ef853a81571c2c39088cf0eca224c465872d0dfe295c55e87b314e61d7477982df087a02ac55c86bd0ab21c6433e81d1156505c63ea864f02e22194385872111a6207440d868f0e161c84469881d03a61d5c42041718c9e19743ea823f0e161c84464871f06d621940b883931076453431583430ab2098467643938e16192c41d914c82e30bfc32e870b0e4223443d088cf0eca23243f188cb0e5a1c7c1b586ff103614fc31585bd02e2151416f843d0d7a19f40ce84a10b3e260a0cec3930342067c1478f591f9e084c02a8503209905c63858bcb01022f3c0a7816f02e206740cf914c8a7f1cb44978b07087a2d242ac867707e20dc45a782210ff600dc503853e8c9f206c327823f10ca1f54385872111a6207443481d3261e07ec5f8486983f62dda327c23f10ca476c385872111a21e8446487fd17aa2d5c38f836b19c2020467c814f02de05c409c818f1f76193c64548658faa1c7c1b588690e3e) (q (ReplayFast.packedGroup 6 0x87a0afc01d0daa3d3491e8e6f2305056e02f850302b5025e00e8097033a14740af419d812e01da05ec63d033901de293871f00ed02b625a8adc812318cc283408f9f8a149a03bc3a9017a023a00ec1e30122007403b8401015a19a47d283c1065648cc3658fc1034101de03b81e3803a024433482c080ef024400e80ad0cd23e941e086cb00ee3eec19690f103431be4329407785f609f402d8327045205142308127070243c200ec52505121004631809106d20cac91983330342148437c93dd066e00743138f6d0b4a078c0f092b700ee0edc91683bb1f8219621dbcdf725720eea1afd13d085e4502144c0ad05110d0e9168609122d0a261a185df044e0a247dd83b706be18aa1dbc67305110d0e14486730c590a2629283bf05120da41dd428981220edc08890f108c218b41a1828888c3089423042898222148439485a505121d0c95b927d0cd646ac31385c51bee48b432c4461a3563fea1dfc3bf012243c47b6862d0c561a8c7fd417382e6294222ac27306fd10e602e877082e72c4c58a81731619105e30d90f8881b47f44074091881a024429285210e52167c4af82c0881b02b4048852107821b443a186cb0dce1492205c6d3140d0fee02d82050dfa143c2e08228877b17941cd43b5a2f645e42168ebc815b0da42924091815a0244292439b9ebe0ffa1ccd27d07750e4e019802302890dd6306829086c7035407281e686bf1c643b843458cfe1af21a1c763062207b218fc31105eb1c741ac42ef83ce039418042e58b520f02171c47313390b069cc8520855300f401d8004851f03dc0ef428580ba017c199406786c6019a11fc567100502f6056823f01790a0e165923a817b02f4315862d0a4e09a42de85670e86178c1a083250e323172134c567146502f629385670e8618b40fd8f790bc60cac851923306660c543b18277028602f46be8adf17e631340a78282843f142410f907f1da1093e1b1859514520aa2125c0e901ae48f4341420f862606fe7dd81bf041d08fe1b48f6d13ca0eec088930c845f1be41ef41bf8df2171c2e4819d806e0cb20b7d3cb21f2390a056c521015a14920a3c14f171902b61b481470ce61c4c0568025034606fa056c3690e2619cc0a38763015a08bc11f819d0c3a05bc0b98d76847f0da4389890d068d08be1b4816d0e2619cc0a384d9045e067430e816f0496053c2a08889188d08be26c871306d219cc0a3822f033a18740b78ad8845f157c44441738abe04f40b940ad8e260da405689f9068d02b6056822f06d219cc0a3876302da093c134814f15c6068c30e823e84d339a40408b7f16721a540d18277131a2c32127c36902da051c3b185d10c4e05bc1fc824b029e1bc41428b2284970fe48248e69010209ba11fcc5518222ea43b5840b04c508be1b4871312120d1a0b9c3e31c62255a056c3690e2602b44ee834682db25fc9748332815b0da4389822f015a285c1a340ad847e051c056813d10b61e8c0b681cf1ed905b60b68173029e0204597423f89b2157c4448af903f62b72117c3690e26280c1a3422b84be2fda10fcf8708563b2a0fac5b50cfe092a0f6c32b065a016c90a41d185921ac20d4c55f0e620e3422f41a58bca1412047c08f012218b40d285271f8a19dc6c741a58a5207ec6c7419580ba0c1c019814482bf06a4316409181221ca41b48a49068d024604881a51a464f8c33b80248123069404881a5032a0da439485b703a207b43528dbf06ea17bc271815f06560cb40a0850e83a319040d481d083db1ca40fa819506d21d8c0f68a2b068d07b60d2819506d216dc25a81ed043e08ac1c68aa88457020411583c12106393c76885012422132a115d23d042e2fec768421f871a2d020f6c36903da0ef20fac369032a16dc0df41ed896a48f40f68bfb1c4507b60e7923d17f612d47108ab683a3196c9f18bee835336ec2818078834f0c4c9198fbb0bbe083a0d2c1950a41068e6dd822503431da419941958a3a06541b48147033f1c4c339819d91e20d1a0cac3690a3a051c3b1819515ca315c69886b9170202047349083042e0f020cac61d032a14546c283690c3a14740ca83f90c1e051c3b18e611ed20674730861d0a3a0fe42d4859f042e3e348cc8ecb091203ec6bc81bd0bd6492c28888572326221c91686110c12174c2ed91952276466c2d9809f05823f320cece610782420c765908d15b5065628e814702df15a41b48715242219cc0df414786d2410c38b8733024a0a22047cd13011e051c2af851d19e1051e047851d157633c409e8cdf16aa020467b8fe310b61e8c0b781471f020d94188871706b5023e66f8d111a0612d404781951a122d54681855d0c462aec2cb808110f21e7c41a8e71087204e409e83e119e21fec00d419599be344468184b50cc61c04681855d19be188c55d81e90b2e1e6443b8c8912de0c4c67881950e6e204448841959576337c0158b55248e0204527408f9a22132c66f8d03096a188c0f4847a80af023c22a922b0e76105a00dc40d1f960fc42b586771f92379402b801b043e02d406b810908aa493a0bec55f0dd105d62588ea482e30e5471b8c7682b31bd408f414b9f920d041fb8594826312c41af82ac82431c643c486fc80ff0fc43fd407980fe28841128079145e3f241fb863c81570c7c134837e81530fb431e406d80da02ac5968c291522) (ReplayFast.packedGroup 6 0x424c70d81910715051e0a38721118e1fcc0bc8445201a14141fe417997aa2f1c60290e71769051e21d82b30e42232443381791ff619f40d3900d0886051a0d3c4451afe35cc44f8ca682f31c8446488670fc610ec12e898b08121d342b78d7f1cf235ea044c1fb085e04e404481790ce20a340d34179827205e40d3c06d034d0226335828d0cd616fc206842f0656016c1fd8fc507261dc4044831f13161d3228acdb10a45142673785228a0f15642af8b7a8a0b0b9c70e4445888a19945d38bbd0dbe2f32127c24f16ed12ce1598bb717922f5c2598c0289ab31bc6e5872319890fde03685ab173e2d6458c80150cc20fda25bc06d185a343c68a8ef31a250efe03683df18120e2c30981d9077e10ca179c1d905e512b62568ccc88f711ec6548c4d095a3b1c3828d8a895b371c22a8dd488f7118458c43f7973e2e145988b4504be1c0c1fb4461976e301c5e4845517fd117e6ce8c591b562e14656845582f61c8a221c2df088511262f1828c86830d045f9442f865a103600e836a86bf1a742c8872f0e622cf2127c665161508a670d8346826f1c64371822907be093c46d885906be0f7c1148347026d10061c8838d1919069e0d38ade87ff1cbc3988aa084d326f432f8a14845732b462c8cf317ee36bc1158268833b156465d4143833a050a18dc39304fa0c6a1f7c3ff1a1508ce11985e886a3333c3ba8c7f06a2372209bcd151602074c09b435f88020fba17dc2fb17ad0d1e159838b06be0d1a205c55917fd100655f813d19e505e62c0856102f227fc2a543ff998e0e5463a43fd8e5e1cc464243fb8cae194435590ea87ef0e448b088c28717093c3f5838b0ee90fbe67d8fe319e50bee5db82fb18050f7e398872d19990f6e8f7874887832ab45808a81152a2afc8c28afe877f33141ca8c6e868f430c1a387ea876f333c5808d1518fe36f42258dcc8737204c138439992261d221b1cccf16020d8c68a435f83a60d7a0c6c18d03921d321c5c73f0fd620743ab8bc9072a2eda1b1cc7f07b637220c4c18903921d2a1afcaad072a2a521a3c1d315010d063328d90829304fc02a81fe80d701ac560403f807e0522119c3d104650c9637d86f50f821e244fa874a863f1d1482a865084cb04ac2b082648637173c525430390ea230a17bc5af0bf505e67d58179213a0bda126c5810ac207f412642fb97922a042258bfc85cb0e0411e82d181ca1152160c1d301bd0afe87b8144832b140c0ca426985c21e42127c269049d099687b8ead04c90a9e28e819485130fdc16840a987ea02a2134c38b071e3232127cbc907122f5a115cdad045632b2117c6fb045d092e8a782a68453157c2ac8d9c83fb158471441e383aa074c68341a7995231346c083db19d5052e189863d03fa052a0d2c7011bf1068607280d3060506768ba90dd1ba9057e732845e82b71cbc3988cba82971be404b863c828f1cbc3988cb88287375c6fd8dd2826f36bc5808dc91fca333a04bc44926ad01de1fc81a080cf140c7fa4051a64e1d2a01ac05f0735001679889cd085a3cbc002803503223e4201acfa7085a3ea2010c03307fd0076028806706d20074010832900ee00d2047ce6f07f901de11085e5044e12b201ac05106d218a43fc80768043008400e805100ee0da42938269057d008603b808f006a00740288021049e0da418a8097026e18a2056ca6d028e2cc204bc6710b8617a2047c05106d2149c0288369003a019c03b808f0c5225ac04b408f8ce217a437c85c1015901de028807700a20da400e808f004218ac01a824f062a04de27d8e76811f0074028808f00ce0da431683f70bca0fbc01b824e812f159c04b8340815b00dc198408f803a023c4b5805100ce0da4316862b223a1d040a5809782860c94120408f80a201de1b4801d0c5a08fc293405182da0142035c0ad15ad014603b801d00d60ccc02885011e650146035807706660074028862d22a2069419b4051803a0ccc0a1832b062a1be49198c6302b614742818501066e4adc3a1862700a202f4047922d0c12196413883631ed9023e37c86fb07be190c6fb406b80d6007403b86691f8a149c00e807700d639bc3348fc5033a188404782950cd236c47378f330e5213dc2808fbb065a1be429e87c121921a64227408f8d2e1b72035c09700ee007403585e50c5a189c09b84ff256d01ae00e807700d618b4335808e82a341e41748ffa80d701dc00e809700d604dc313866b0e86159c12584271eb6132c2a98db10e52069c10f8ac1185e34746478d190636346a09bc3990b8a187428e829504961a8c2bc406b812e01dc33782250c5a189c2e2871507321a8c0354097803a01dc04b83110c5a18ac09b8ea8812f0c4482187170a0213ec37e8205256e16fc0a84077812e01dc631805106561bd41a3415ba2260eea048c35f1d4901de04b815f003a01dc2b38091130a056a048c15f00ee025c00e856701220c9c0a0822900a2078c8b4802483c7078c27d851d0ace26141fd86290c1a087a114c01d02be01dc2b38985003a01dc28e809720d60c7c31441e388160b92028ce9100a1057e00e80770ace200c2f94077803a057c199850302be01dc00e83330a4e140430f8621277605bc0d0c21f0049057e0af8526833b1b3c36a8ee1081a0f020afc0770c3e025c3108295084a01dc04b862102be0074012862102b6))))) (q (q (q (ReplayFast.packedGroup 6 0x89c1c0818308b201b42b28677088e0fb4009406d802a0c4c748801b028601e41c0818308b2407c03680ab024219c40568088824302ac28a801a815b089417f85631f920ca456f8ceb03d202b43c781d3219902ae0a18449003502261b5883080f300540a182270442006c748824d0cd6145200dc089003607cc284401b802a051c044801b00f219ec05591e50056148a00dc01b0c4901e600d801506260dfc03c813704023cb203cc01506d6452a00dc147002a0c4c315871900f2006a044c0150626051c1bf812102860a6402d80890e3202ac01587710c02148c3a18599130500ae1898e910056050412040798cf208942de80791f3208ca0a3c6450029050e79680148037005430d801b1e5904de18981370701006e00a8719062616f411086fd00360e0416891de826f0b4417c4089802a0dac09b8089028500e61c080390e95022691983131f760dfc14c84e100b60224280856c82870054189836b24663eec1bf805b09be19c42938fc50a4904de00a836b246604841128624824300541b5923306263eec1bf820105ca016c26f866b0242201c00a836b24660c4c7dd837f0402016c26f82e50cd63ca2090c01506260dac7dd837f2466016c26f820105ca19ac044cfc502760e0203fc6ab0d5203aa037c6692365005603787f90a4e01bc130806f002a479c03f80891952479c6ba8d8106422b7a03fc01523ce01bc03f84e308de048203fc089002a479c6c88089002a479c09b806f15ea01e47e98d8900fe32a209bc5591b0101fe00a91e7189a01bc00a8af523ce007438083df045d006e351814302a2377200ac01d00de1fe400d806f026e051c03f83f7002a0a3468a401587ee30241ef801505660c7c115828d05be1c0c6168c8d19f6344c39f830b04be13643f3880506f60a2c0cb81a8828f2bd40364143868618b209bc01b00de2bd40368c0904561c0c09b401b80361fe4037401b803a006a06cc2150349006e00d807f01120bfc1b581e9076e0bec1e080d905be078c86640d9972e2cc45a28b8d08962d6200dc01d0c5a01bc76b867d011201fc037871907b61b8c0c480d905fe0dac405801b0782050c5db82c11859050e00d83c118120f7c0a181470d7e102c1ca86031dc63a620a3c2b9028e2f5c1738228803736441b181390035051e16f86bd1c3646da0a1ccb3199e32340ce814f1bea0d1a06cc2ff16322e7c5a286d71722097c0bd908a81130a2403fcaf500df007403f817900de036428f806d0112479c3e4818b098a1c0c0a18c4d1952362c67584551b01050e03683df173e2e6c5988b4516b22e442da830b02f61bbc40287d881b305e4036808907be1004037807f01b200540a3814b09ca09a40fa889d111e22bc25b814318f231f463f82e70689050e036801507be10040a1815a82e30b9c19e415b999a32b466787030cba0c920a3c08907be2e7c5cd8b31168a2e345c28ba10b6a0c2c26c87030fd90366037817900fe479c06c87890b0215841b5832b065a088c15f40d980da3f4c0bf808907be10040c584c50e0603640d38d8b189a10040a3830b080208c42da887f114619fc3ff835082970dac0d141478606332206cc06d173e2e6c5988429168901be00e807f049e13842b185530cea3f147378323011205e41ef8079080203640ad81a71c66051c380806f0b620c240b8814b18c2380463341719992305c6598cbb09ba235a0a3c147198d056e5a2815b1731050e3808269113a22fc3fa8815111e221425b817102850c961ef8cc9199a1a34181cccf06063bca0fac1f5198d092612486ed222107d66e88dd31b9e31d41f781f4864705e4144c01d00d9093e03f862500f3288403c8225003a0dac42f422f99d62de41ca84328317117c67941798c5201fc00e8179044a3cea0a5c0891cea052c044817b0316093c67d418b82f61c0426e857113420de42d783951a1d056e0448b31045e2e420a3cdc31732373c63a84551a1503660a38cc4817b00ac195821d017901be380815b00fe03640a3818b18c2319c61684dd0ae205ec0378663189a1f0c63f418b811210040a3814b0e0205ec1278d0f031633ea127c1d90d8908be3808b9b171a062e2d7836682970c2c6e28cfd172208c41ca81d90691051e6838dc1172e05ec26a40d999922d1460b8c8d198a08c40ec836b03d20cac37690bc81130224630870d18f1022638787111b7101fe314801d0112051c06c8327044e07ec0a5851f003701fc00d414ba2a2052a06cc677062e0c5437c86f50df617a41fa83ed0c7e18f4918862b014603644f48dfd1229051e0448147049e062c036862b0a3e19c418b86f51b6227dc7168459051208bc20b93cb0e8d062e04486f90cd6093c18b83fb22a21164226818b028e3904193832303d218d2127c147011205e428f806d0df218ac33885e913ee0a220bcc3770c55051e0448317064a0c9c0a3806d13ee116429285671f91051e1928e4101120c8c10983170f12062c37c83770cd60fec7e287430aa605e42a9824f06be14cc17f82b3028d093e29982ff0566051c127432581121e24192806d16f211ec67543258df219ac1928336863f01b41ef8bf70e0612ca146c01504561c0c1df40ad83d2463c05690188113022429341a780da31f42568d12811318a400e808882f32de40bc846117ad05e60ad8b7905fe0d0467582db1eb2) (ReplayFast.packedGroup 6 0x4a0ffc01d19c22dac0128f790ac218740ff42a3803a338414c8c3f072a2dac1c4802503b20ec440b87f70c3a439c6b04299804a0a461b2861d0531004e002801302630d940494013804a001400e8cd516be0a4469d86211a7e0b9c1518c3303fa08c489982ff0cf208946dd92330262324c1ca8012854700941488299817e0012148c005051b1874012428b9b6a0b9c5c34289823623fa13cc2a90109022e07b808a84ef1884002426980d2027c246882c81fb03f414381d305d506960ea81d31a0904de002872b066504d61b28a1e81d348b48388f7708ed039607380d301ca1b5409a40db81d2009431080db16d600749198b47026e05ec17f8b0905c2433209bcb47166a2c7c1ca90d681b7177c3948b5f01b62d8c28e8a5916ba04f47d1805b0ee103a600a8b6c81b7036c074826521c6009430e8b67084e40b486d8ffb0bea45cc85e40e98e52036c3a3856f01d2035c24e90df04d2438c7038e090d66128435a8b5b0602169c9088b610aa615ac186813716b9036e2c680db094a12ac87081a50846148206dc0db04d32dac132c6210049036e35989e50b1a009430e80db0d62039413240dba1ae1aac1518f230396406406d905b163e0cec85e426593ca2d6c01286770b1a4002130c4852515097e21582fc849f207c16e424da54620a42888493233a07ba125c041010a449c07b90c4848f091c1258a7284830394120424b85ce0b6c53f424785be0b6c55e4243829e31b2120c0d3060908fe14f82fe83172e3c5ab818b170508de1749262846703a49ac422f96222c3c5818b0708962c12010c01f004108ae2af8a5c8307060c5a942298e021c0c5bf4223964e053c5c3421d94022fea10dc0d3073d081681680de83ff358461f8c9f08aa352a06fcb6b168e037c58441fda0b6498a049c01d012507d658e814f169907ce9e590f90e8d057e379815e83c744f4249914283af29ac52882e114ad05ee11290a2817f1c5c188926b017e0884851414186221c5c0bd926b0282060485141a98f4e41dc3d38f351f2d069e7d89262834b2d7c2b88b6083470fc4290419d895e161a0ccc72f05e5032e33291b71d8900c638b803101960c720c9c3830cca197458a417b862205ec93580bf043a428a0c5cff3168506162ae855f17e9060e5a583e3168d05ee188817b065e081c0c0c35922b20d6c072815c82ff29ac52a8731058d05ee13e80bf86b60d6405f93c481b71c5c06d835682030f8c08041798e621cb4554415f8df60d62080c40f0e1a492c87a88570ade224c080874682b748b423e847e82b31c6c41b41018cfa25a206cc10101f23b42059c66701b1025e13581ff0166025c360401b80360aaa0a5c20d02b1051e0c08004812f172c04b41438ce6001209fcd93000904de397819282431c747f7411f81fe46c2068c5c50c0d02ae15b8f7c811b18fc1ec407981ea1e1a00dc055003501b665a843719550146135823680970ad41d586ac806f04fc02c81fe8037092c11c80d504f1005638f800480273d2488a400580261c6c1888005002a3a440cc8a39005e24741b08243006e0144009871b000a00547488311033200bc51c891d06c2090c01b8522802b149400a87f9000a004c38d801508b6006c12384fb24f5006e00980050622050403c4015802a148c00983110036012c0028015072601463a992210c29012e009800506221c6c1b0812500a1006e00a800500261c6c188801b065207b41ad401b8026006c00280150096148c38d83110ea6479433b831a8097006c00a866d23ca148a00dc005002a09f400d804b048e0a9406a823880970054009800506221c6c2918319278a0d8200dc0050026318c00a801b00da2fbc15983930272148c132804a80db004c38d8005003602347cc401b8036189202bc39b04ed006e00280150726051402e801b17de004c63182b30272148c3a9804b996e1864384815f1ae900ae0e981d914f1006e8a88459066d00560098311000a13ec3158ea90c5900160098015202200ac03680050a46004c18884e713e2182c03c40058a4a004c0028311145e00ac27b84e10c5900160368013003600ac0258295040e001406882950596004c37b80152086138c27c860700ae18b2002c01b0096081c14a802b0026034400d8e4100260c640258207030a1c6c015806d05960c4427c92e905220094316898f0b3e0012036c527023e004c05586250cea01b208fc013062228bc055c01b0056004c055804b052a081c068c75309d9012e00d80130e36178c02540ada2a201fa055c23f0c5100ae01585248113034c74740798e3601441b0402b8a4e00ac009871b06224c541e8801b040a017c6ed406d8e36012e1d3874a8057004c188871b0dfa410c2ef8fae802b004c00a8a390e3600ac209874a8057004c18880150e36075c1b090b30331005600983110662080438d811f00260c4400a8a2f15ea18a200ac0130e360c4400a8199147224741b0821b0b8a18ec06840159216004c38d8311002a1bdc00d90eb01ca13aa00dc01320863eba00ac71b07321bf2009c01d00da148c025801b0ac613840a1821d002600541b58fbb00561892036c0151d22012c0a1822300360874274801306261f242c081fd06aa1892025c0150626004c03680150036004c0a183130096137c1bf406d86d6150a009c01b002a0c4c7488143044a)) (q (ReplayFast.packedGroup 6 0x2c89d8059001a00fc042803d1f7e140c0ff80b107790036001913d0eda041485e8107226603348a0848700d2043c89c83ab0f260ee44d8400b820a42f4083913302063a940669141227a121c034810f01da035c06a80410f5202142f5876d0eee4b8c40f884f00161acc35b91450d6244e431781b124ca4b1c897864d227d002e0669141020a42f40839133090e01a408780ed20b212fc89f858d01ba421c04d82ce801342f41758ea48007000406b83752795000606b8001000644f40138427022e48d2001d143000644fc06980d501ae03348a0858f217a156c7a8810b1d4a04448998489001209ec143827f21fe44bc2858f41228a18bc15b86b712f64dbc426400981a6035406b80cd2282163c85e855b1ea2042c752803b00c604448998489021e03b4462877d0f024b14971884f0b2600fc25d86b305ae4b9c2b985ad083a44ec2f58008800703348a0858f217a044489980d301aa035c2ad8f5102163a94244810f0796000c462877d0ef24b1440f900f0ae210fa001c0cd2282043c07680d504f60a1c13f90ff225e3d043178441107e207c97188470b260b7c25d4001819a45048a18489021e000489e80031ea2003485e810b02223a94899803b001644fc105807905a626ca005c10b1d4a00ec0889133001603348a08489021e03b425c89b3109238d43bd88c504f609fc179400d813201a406691410912043c076800d05323a940868064853303348a08489021e03b462481f980e6073c08780d30545002e8a2800b226604347528111217a01a408780cd2282034c0fc82991286212c151d2e305c90a660059133022242f40868ea5019a4504244810f01da1a1c624810f01a64b1497185f70b360ae481941f9a17a026406691410912043c076800d801a4b42005c09900d203348a0810f01da0adc00586048007000489e8003228500fe7528e35007e43fa001c0cd2282122408780ed0972041485e81031d4a01a406691410912043c07688470006041c032c115226500068a18001019a4504244810f01a6019442592e3022a44cc0838111021a0ba47a84115856a44e2000c0cd2282450c24480011ea2040c08280651d4a018c85e80cd2282122408780ed108e000e00181f904320cfa032c10f019a450407684b88007018c425884725c600340018084800303348a091430912043c0768099000240cc03281bd240500060669141228612240768001217a042c7528063022a07e410cc91d210d082e7528063013203348a08489021e03b425c800b908e004489c4001813203348a091430912043c06a8115103e0034031800100163a940869133245a44fc03c844104f60a1c13f862f21fe3d048974115821e03348a080ed25a1044e7df82f9227d043e0878027021e035c8a28113022a44ec8fc860d0e8d04560899143019a450424580ed08623a940868103021644cc7a890bd0d6e03f42c78f72822703348a0848b021e03b406b80d311d248b489d913f247610c404f803300463a9490b810d0206057485e91331ea240cc07e82b700ca06bc953410f819a4504048913d08560426029913a81fb010c97490fe819b03b408a81090226043c8998f51217a3a9404c803b00c603348a280fd0556082c04290ff05521b2417e913d127e0a8c2f282190ef618b48978299056244fc246931c85fb033417dc02722890be60c89087024e23ca179c50b225d0b462e88024855703348a28027227a043c7528063022642f40848f51022a44cc155848d03c644fc2ce80dd057f064484342ab8eda026416740fd821e3a9408990bd01a60b42066c10f1d4a04247a8803b022642f407682ab01fa450c066893f057e0214175c33f02d63dbc7df42bf819a44f424a80fd2286045489982b7021e3a9403181091ea2026408990bd01da1db415f887d035a421a066c0fd22860aac89d811522660adc0878ea502123d4408990bd01ae034c9e582eb24761b0c91685eb078614ac89f8491032210fc8438843108a0afc45387810d361a4416f80cc81fb04247a88113217a061408990bd036604247a8810f1d4a125c076811522660adc155806313224b8c06982e9127e03f49de907107ae0c9c91a42eb821e044c06b80d327a60cfa174cea5217a0b962cd82d1867e0ae60b582b8857f1db408a9133021e3a9403181091ea2026408990bd057e0b3e3c99138857f034c06a80cf092a124489e913f1272151c260808885570eb489e8495022a44cc15b810f1d4a018c0848f510132044c85e80ed05564c743bd82a301f90ae69e28fbe854700ec2f282a3052a09ec05740fd81323a94031887d0fd200ec8998e3521fe03f43d842ab822642f4154c1b3035a06bc8a182a5a10e42fc81942a3860e06160cd8fbe82fb35bc2a9817d208a14e20bec535134a35bc00285a7030a085415185d905be1ce436d866d1b1a05f2151c3f31add06960d28616815b02b4358429988ae132c28e83f883ff17941fc41598c160b3c8ac413f8a8e4152028c6651d8900de09f8004805b19e42df826b066e01440168036827f009430e801d19c22dac0ff8c9f027e0c4c389802513ba358409892331f76084c11282210bbe178c8ac813917d21bf43a1815905b6135c3508553187e473c69984f310a61f420ffc36d003a2dac6708299187e0e541518d5515a2074c0ff8be905b60ecc40b87f709e2) (q (ReplayFast.packedGroup 6 0xd2c752806322663d4407a8099095e010c0488155228a0adc022858d0ebe06e40de807881172474819404583ce07a40d583a90f49010e01d80f523d21ddc42784ba8013000400484310023025475240099ea20f84257804b0086011400190bd00123a9407a801104f604743c0884f251612ec2c686b3003a238203cc2192065004600190bd22720024752806301ea02640008e5100f22124423884f107a022c04e8301055e0b14164887d002244bc8a281bb036e450c31b9033210e402c89f409d83c2002407a80990a1a02748a282c310fa00440dd81b7228640cc843857f190502762d282ec8117000c85e91391d4a018c04c800126c606ac3c682c32356451203cd28b0976163435982ee808b44e405180a5014e3a44843912f08f20dcc4cc404380963a947a89133008620940258ea522663d4402280438efa20fc42588c50086173413d827f21fe451489782010a160b34139913f0c5e4b1a022d1331d4a011404c8003217a4b1497185931c6a095403c8fbf00b6022c04e913d12c6018c81980af02ee0bea057c14d002502767df839d0fdd022e7df80630066046409281272066421c0da8177228a0a0489e83c5090e106c3f785ad07ce1c3426382f7080e223a03cc003217a04e40b39033038649ac0b04061924240ca025c001012900262458489228a19548a140038002000c7528009206605943e68fbe80132474004801ba10e063c7df400d89623d42004c0031d4a00044544003839e01cc0b5833f1f7e049400180090f06057417a80e7084d00260018073039e00240b58fbf067e44f40f1800d03da13bc281913b127e44e4843832b00364c140c88f508037010404d806322661e4c41087ee801b01cc0e7891d067d001e37c86f50a0610e2001c073039e05ac7df833f06221e12000c0d3000201840018f51020600340018f5102063a940839133000e450c03090bd036603348a0858f021e03b403c912f003609ec14b8e35009644e203cc0630366163c244809d056217543b3811f0f7a4b8c0ef82e70115006e0018f5102063a9403181072266001c8a18061217a06cc06691410b1e122400086f90dea1bec07680d506fa421c89c809b075642d2001c0791f7e018485e801b01a60644001407980c2066c85e406181ae034c06a855b02223d4489980791f7e018408b8089832e421a030c0610efa034c06a80d70ab63d440858ea5007603b4057406180f23efc06980d501ae156c7a8810b1d4a000408792e30b36059c030407980020c9c06980d501ae156c7a8810b1d4a00ec0889133021e03b471a90ff0b260a1c3b7877b015d006e00380010df601e4843854b0e82159400d8f510322065c85e8fbf02160444899808900b638d487f82ad050e2c2a044c00100f2421c00d8f51032e3efc00384350df21bd43b8401b800e000437d80790a9615943a08551210e033c08290bd031e3efc02a9123064e0c4c31e8315089a006a03cc21b000101868198029825e2482006c163067d002e437857a800f001c89d810f019a018403c80291d4a092c3b987bd217a0aa4076800d1ea2041c899800b0112163407e81de801700347a88061217a0434843818f1f7e01540008007227601e4014800b021e0334752824b0eda207c8a080cf0a560b7489f83d50c790436003913b021e0334030807900523a94125876d103e00048a080d30266061c49381b0801b001c89d810f019a018403c80291d4a092c3b6881f217a00048a080d303220034843913f0266061c29582dc80f3018403c90bc800f018485e80071d4a01e60818f510002034c0c8839f210d00360cd800c80cb063c843400780c242f40fc9033035e01cc0148063000203348a080ed11d244f42438065020e44cc08692e30ece44bc1068079013e026c89f90870266001a03cc079227104360398001021e03348a080ed010a00fc01e810c80f301cc03090bd11d244f40328107226603348a0848700c6043c3c9876d00f200fa0fcc00101a6058e097831102c500a603080010df21bd40698029067d018600086f90dea034c0858ea500c244ec0fc80292066059c2cf8fbf0a0614820fcc0cf01ae03542c5913301a6156c7a8810b1d4a043c2cd876f0ef6000406a91ad008609ec13f90ff225e080c189827080c3033c06b80d50b1644cc069855b1ea2042c75280010dea1bec08780ed03f2421c03091ad032e09ec1438fbf21fe04a402d850f27220f0c2e8900280c307e484380d301aa035c2ad8f5102163a94067858b2266000437c86f5005240cc0b381b51f7e44e415a8061050e0c9c87f4061819a4504087809900c605dc8a280010dea034c37c8029206600ec0308693227a496c89f41f981a6035406b855b1ea203348a080cf0b1644cc0858ea5022e23143bc881f0b3e022406e81b18a5606c208bc0010df21bd437d80d504f609fc08b41b185ba44fa08bc37d225d04361938fbe81fb0eac89c400d85f23efa001c23d210d0006001913d001a3d440008069019a45042439139021642f4086913301321e4c3bc80fc82270b441f34001801a000c89e800100ca42f406780d701aa162c2cf9242816344cc87f803f262e010a03cc5e5004901967a88ea5019a4504243810f01da07e441f884b09721634044852b01a6066c2dc8112801b000c89e8001021e03348a080ed0206041c0828ea50012) (ReplayFast.packedGroup 6 0x20ac026c82300123efc0248112808300040208011094e48ec01193cb000201048a088e92276149c30e92071d4a10c40124041894e167405284d2807f187c28f400b80123efc03090bd0116002c23380ae8017018485e8083227600247df8003000201e48a0803f01ce120c25191430366163c0c7804d016e421c752801f224e002c0c3403f8082018485e80a700123efc000803f031e421c2a3813f08a600cc01183dd00fe063429b80b88083018485e80792282020c89d80030002450c24481b30b1e013405b8ea50046449c227800b8eda14ac005401b8082006a03cc061217a126403c83d5247501860448f5100c2126422e838680c345040668003010644ec04c8ea5224e1ddc427876d10524b8c07d8063074a018481980bb0386421c04d80c7036e44e2063c487010644ec0538001105a0abc07584a5228a1a1c12f4061890e018400180832276026475291270eda4a8c97180fb00c600040f791430b3e03740719087055e026c0da882c80c300247df81190236018204cc00d011300247df8089013200247df8003017640cc08d80c9228606f406386af055e48b489e81e30a2241d407780f31d4a033e8419132818f02ec81980c9228600247df811b010644ec0019141018e0336916913c818f10ac24380a383de14443ce883327b5020e0048fbf0006028c7a8922d227a020c8a080f50336065c85e90871ec23a9404882790eda02ec819824d0192450a05dc12d1241020e9168499010500ee0048fbf0386071c01d40b1a26a0212052c7f92795028e000846311b9020e22b8079070e42f203cc4990002020c75284cd00f201347a84083814644f424c80091f7e000c000807301061db40cd8f51016e3ffc1ae80bb0046151c49f8451228609348198575203e09ac808408381ee00247df803d00e6126400180010106021449f84cf079e073436a8e348147002400d408b83363d4203cc05d0b5242f202ec00903090106288808a802300441e682831eed00fe0048fbf038a072401dc0652179004689d858d2282000400880030162003e893934504c100260048041014a003c89d805d0a060f3489b8fe90ad219dc0ad400f801e000400487cd1d4a02947a8803b01de026403180410b1a000c03c91410b52168c2ce849b217a450c0d9803f227e123c1e38191210e028c066828f019e20fc42292e30f02031c3c640cf875244fc21f852b047a44e41d5913310120682066c0ef0076064484380a30366018c00180010f761ee43db92e30ef644c4063c69b0d020abc16980eb01ca44ca060c0270b3a260c8384079808200043e68ea500f21214058d22d227d003e007913f007f48b4020400f8162450400087cd1d4a010424280792276140c01f800e8163000400480410936021c50340a58012000411c856924224a92020c00100121f34752858d000644f402091410122121c07d80792276029425c884b25c6166c7a8847523c9029603c913b01f600242c68003000223747a893c70b350106020913b06ba3d44281805d001216a485e813b057d010600485a9217a16748a180010f9a3a9407b913d000610b402080850eda093481981250f0a0c640ae4079801216340019127268a4a2a02ad145056e44ca004c0090a41010e02e8144807f04ac0948078801f3c9402e9137079a18f422c832a801300248a085032276003c277800300021f347528041224e1dbc41182d107d1003e000842b086244f40078ea48013000400484cd1f66127c014ce430a4d00262b584ef0006462c2818ea5227601040048029227a24fc3f788270eee166c0428f5101f23a7c8994029893639bc5fd4009a276462c7528001217a002449f849b2209002607b8041000602143b788230fde0f9489e83c32779000e00190bd001245042d480a4801300240ba8029000642f4000803f0b4a079a01fc009000642f40e180cf206607a40b383bb20723efa014c009000642f402a80cf01623a940668001000642f402a80cf03ca010c06080c7075200240588029227a09ec3a193b9054244cc71a90b9007d033e00484b1000642f40e1903300123a940b38fbf0476479c978404380aa002400190bd03c202c47528043019b4bc43cb8fbf003e059c0ae9032808700240588ea501f60ea4014913d090e01a49dc874321fe0a6c15080428163013490887c480ab00242588003217a00040f381c32066002475281671f7e08ec90892f0808744cc71a9081225d00a600484b1001212bc00190bd1d4a010c0148fbf04764bc433d8055015f11943a140a5803a07a202ad2f100aa08ec8c48501248a4c149ee40299d4a010c89d8003217a059c81981c300522484019816102be10c42128ea90049010e0048003217a010c7df81672066070c014816102be01e691a8f76808708d411d4009801244ec02180e7120601e40529033000642f402181c5228612bc89e80910a22004a052c00902110276000834a8087000c85e80092276010c03c903300a63a940b38fbf0a06017404e85a50e8605149ee85e7053e081a04ec003217a00040f340438002002489d834b1d4a44cc7a880430d6e45140aa913d00f240cc0b38fbf032a17940584079800642f4022c0010089010e000800922760d2c7528003217a010c71a85e5032a3efc0b39033008b070c00e81e48087000c85e8001261a450c24480092276)))) (q (q (ReplayFast.packedGroup 6 0x1cb41c783a902fa004c5be82db15c207a40e9800f0d09004e0be8da7201a1fe43838da0802307a40e98757001f205444e83651c0d002e2f5800b00090036395800480170e846288fb7001307f40498000800728a404b81488003000c8a0801b001e48ec1eb84270022003485e8009000216a428984d3067200fa001c00b227e004489d83c700963a9400180fb08620b44801400f802244ec0258ea50036002c89f80030936129c8a091430862449c00780130eda15c412740118022006c0aa83cd2476129c0144011803e004400d401f875a006e00690bd008a44f400690bd000240cc00d8511261a450a00dc01b001644fc89e80230f2a20f42dc852b0066450c2979087001a42f40e08187003e485a019d13d001644fc81980230f2a20f42dc852b0f364e7c00690bd0002071401d8245225e010489c803d210e061c363801f00661b0201ec2bb075206d49c6403ba27a002c89f83cb091a40cc01d841f00461e5441e84410b6a16e43cd939f003600247df811b00d2027c00091450d1217c431892bb21fe011c3aa81f7007a421c0da852d0a6201041d48e0f1c2244e41b783a28083003485e81c50002104201ec00b227e003485e81c5107a16e42958001227206ec20883a907460db48398f4e804740cc0048fbf0006008a01dc0091f7e000c4179237004744a489c401ba06644f4005913f00123efc0018ea5007a006c01d8023201d00ee00d804100123efc752803d2066046c005913f227a0f2c2468069001a42f404f80030122055c8a28065228606f40f7875b0f2a1e740f8883d1066110420f862f0efe1a2483a80f901de44cc7a882931d11006e0208ea52066002c89f913d091a003485e85112286006c048840f241e1e2c359852b02ae01342dc914522ee210a00dc00d217a167c0e280091f7e00f4005913f227a0f2c24680030036450407d80850eda1ddc414881f109e429c2dc8441007612ea00dd13d001a42f4005913f00061e2c00d852b08da16e47a8883f25c6166a020c0091f7e3a9401e90330236002c89f913d0796123400690bd000644ec49f80a32286167c02091410f1614ac2dc883f104a044a020c00d217a0714005913f091a000c89380fb0eda1ddc3d4881f109e4b1c16e9059007719fc2958edb2289006e00690bd0002006a011c82f106648dc3bb87e102a5006e2d08fb2801b01747a8800d00c605d2006c00d004645042c780ff001644fc24781b3013e00247df8041105a1d7c957818f210e006c011805d1ea200ec89d8001099201648a0800b001a15bc1e68061206601548a289030d6e039c899807500fa1b02030c00100ba3d4401d913b00b202d464186d90ae9010601d913b008240cc030801b02aa451415b80732265006e011805d1ea244f400d84b10121006e005801b227d0186011805d1ea200ec89d8059014200348a0858f01fe06cc2b7800b227e00247df800300021eec42581df2432063c16c80b50992421c8998293053a04b4641808d04221522020c2af004600348a0858f01fe06cc0018001008244cc03086b300e6451402a92af0f764cbc0ef405580123efc08d803b22760034001805480e701747a8803b2276016415e912f046a4492030c0091f7e046c01d913b004601747a8800d2282163c07f800b227e123c00184bd1096213495788a703de44f44818f7700fa12a42f591450efe1a2a020c0091f7e046c01d913b001a008c8a0858f01fe002c89f848f0366027c00180ab228a010425e884b255e01560f78155227901060048fbf023600ec89d800d004645042c780ff0366000c16c81df02aa1eec89e92af03dd00ee011805d1ea200348a0858f001644fc001800f02e9008e0048fbf01160104011913d007612c449f403b807600340d9800b227e0184134801ba58a006c807402380024ef4011849b00aa4fc405b405588e2021c778403b8002015401d8ea50036439489e401b801a002400d403b80e6010401d8079127d00ee020800922760034000803b227a126c9de80c1099a0fac290403b800600247df8049018602143b682af001644fc24780010f5209342f59033022a44cc01d807f093e1b34056802480ff4514343804d006d015606180091f7e010489d8049001644fc00180551d4a01e489e893f016101e624d842722721824161914480ab0454067404d8daa1b2402a404180123efc0cd835d1ea100368a18041009a01e402e800d012101e60269143008200247df807f00f224fa03fd14300cb12742ce800103d501368a180091f7e00040268065093a1674266846d0115019600180091f7e450c03f8ea5007a03dc0428777109e1db4020913d228201747a88089206606bc03280828113450c02e8f512282010489e800300123efc03f8ea5007a03dc042876d0eee213c0e582a901070284005913f091a0f2c414841b00d2027c000887d055e03ac25591450d0e12ea03fc09d009b0134030c0f101ee05d47a8404d80c21274005913f008244f424683cb227601340048fbf00d2027c0008083263a0abc03f80a101d601960e4806480ff00240458fbe80c3002c89f8041227a12341e5913b009a2124030841b00d2027c8a080ff20b201fc98e8083835a06bc152407f8d6617ac0048fbf0092002c89f82af0d0e451425586b10c5e00942e88a1c80f3066c0064061801644fc020913d0796) (q (ReplayFast.packedGroup 6 0xe628e8a9c806f005c00580050e26000c13b8aa5003e2a842ab861f154e040454f4019802e002c00c86651536479c53840198006005c005801f15420ffc01b8a9d0aae22fc42a88611122005c005801f1542136c2ab83ff000a1c4c48088fd153e289c9258071154a1874553876b081e49cc386851b0ade048c3a3867d002a03142fc846b045a006201bc017001614740024017807200dc55580171552197400e8003002a2a5c25a8170802f005c01cc01d0e79005e54d8039154a000c2c6801707fe012419b8f5b006e2aac2ae80050e262a7438184d10cca08945384049800a1c4c2c68039154a2a6c00b8189154200dc5558003096a16fc1f083f1153a10e472684370cca214c53888771f8e4adc0e7846908e606a200bc1a3002d00e601b8aab0cc61c042ae80050e26000c54d84d10cda000c00283ff069a159454f80e9154e103c3958e1e806f2a6c00e873d000a187c5538037155216d40bc855d002a188455287010cbe02cc45f8a71110a1384001856b12ae2a7201bc40300090026546861d15de002400a403182620002001c0050006099401b4003800a00740188a7500062a140258024800700e4567804915320094112800280932abc00a82e700722b3c1c4842115ea2b32018caaf002a0b9c1c7804d153200c45428421009100c63598039159e0d9414686270b7e19ac018831106ca1c5c0c083a0809b01340a38a84809b1acc13d82ff155e3b4c19a838f002a0b9c01c8acf009e009430e866b159a05443a182310aa6383406540498092009201cc03900aa009201cc005004a01240268a75002a00e401b8051115e2264131807b1d9e2a62026c01d0099015601c8037000a19fc024404d804a00e401b8015155e0b9c32e80050c3a2b3433f86bd116222447798a85009708941d040498c3a2b32011ce35002b008c3fc800514ce00ec00a822b14ba1c4c0248a650202297a011c8f7000a0d3c0248a65005201348c781e914ae298c33180150456012c3808a5b14be066453085a700460bfc3ef404d80520054115804914ca198c52e803b00922994380804b003e298439788db10b2289c52f4015802a29b4098801d14ae00ec0248a650e02013401486630e261474313805514c61cbc396817f14c229a4919826d082901560248a650052198c01d8701058e1474531404d8262007401d861f14be299c20787130a3a07cc0f4918f21b5012e1c6839114aa050c52b404994b607ec290835314b5011e30f804586ca0502014c015174200745ab8045165e29ac389802903d22e540ec8b8b0126202c7a94045802a2e8401ec71706ca0c441ac835b13e227940ac81cb278a287a014c00516ee29ac01e8b2f003a2d5c5c5814f0e26202c0e9801f171e16344a8894d0ad2484458b82ff01264064820859f0052085c06c82d520a2413c24485770ebd010600f8734807f017c1de403d803e0074002814714d614740c5403b803a0014395803b16c62d1c0ec81e901b500ee012803b000a013c00f827716c200dc2ac851d14b22d742ff870310aa00745a38ff3083210f459a865d16b62c2404b8b68807700745a38213004a08945848039006e00f43ab80df0076205433e87e31ff60974455403d803a2d1c0e98a58807700141468204807309dc01240298b520872011c24703ad006e11990aa8027092400d400b804600ec01c8cc3167e002c64b82e71546020412d87d310321a12005c213002a331400e8c8707222cfc014817d001e325c00583e1154604f404081d309e9002e005861d197e0cdc660872d0052003c381817d0016188459f8cc305ce19fc0094029804600a401dc621001500a60148039803a321a014cca3192e2cfc5518081195e330c173800b0cee0fc42b5861d197e103c014803309621202019c72b1d7900a61d488e10466420c21381d31d15002e65e8b3f003a0014019800b005100ce00e8c87167e325c1b28aa303d2074c0408e8725d225fc09a402d86ca1c5c1888285279d002e59f8c13002a331430f8cbf0e1e08c42d7800b111e17f464b840f195d002e00a8cc50c3e002a014c0051986321c17380931546304c6578c97029e02043d68e6921064102004c2310011008e00a8cc48017325c0118215178232fc4418ca30052330c26183e309fa002a014cca310a6169c737800f07c601b2011cc13197e16bc0118883146a175c65183e31cde002a011c2310fa209640408aa2803f16044f28004803708c4000401980920f243aa80190ea216ec3ca840f0512146a008c08f1cb9003e007800517ea002c1b2817b003a33bc008861f028100466d2800f17ea002c002836502f6367c188832b04261c5c5be817d07220b9c331869f0fa2414c12b400b803a006c6d280050c3e3684008800a80373144677801b1b3e0e44002800f17ea2df4173801f044a18746d083af0842205c6558891005a3bcc6d1401f801e2fd4002839519561c4c7bc8225062600e4198401b96fa33bc1738c51001e2fd4002817d0e02198c88b8cab0e261d2433e8f651eae1af46d1825d1119004e32e88b2802331443768fb7001a0002007c00f003a33ba007c005002236945be82db001e314413d86210c3e367c6d08fb7042a2494735400f801e36940028011a4c62b8433e82c0801f003c1338da2801f00140078da50cc21cb41c783a902fa0044570400f8cc2) (ReplayFast.packedGroup 5 0x2c002831106ca01340224009802200143898009002600ac00e83651a0a26d467f8ab516a201140128081001e00bc17f8bd11d62085475e92e9221900be188926b005e02f2007c365001e010c85183e325d23b2a015c00500560da4019819e8057001401981fd001200aa019c0050e5600240098a79006200745a88c23002200b40008025010200cc09b897f1c6a39a447084048067002400e8b5114f2004c0128081184600b49748e69029e33d2018c237000900ae5a88c231a0208c40184013800a187414880050e56002400e8b511846004c68040098022001438983a90056002417f8233044a3de430e926303a216fc19b9333050a13fc3b88332801300ac00282910011002e851800506ca187418887130442069c1ac4009809e001401c81fd0f5a00ac00580110e260024029809525d2035419b81da80131cac71a822500120144019904102d24332027c3a903d100e6002861d00570014395804f0016015453c8025010204dc0158038809f002c02a8a79000a009404083a900224ba4290804f0f5a39a40248ebd05ce090c1454049802200141198241047e36c4024404f809e001202ac0110c4d014617382db1801012e7488313012606fa005c52100a22c9c0258b93128a00143898b8701260154107800a80ab00541d48389072a13c43fb8817231e0ec2028c04b172600141b2804f862201360909262809700142f5804b164e0d9405f804480970ea48c781e9002a0cd400287131016088c8ad4011800a1cac00840498e262452023cb71166e2dcc2258b20806b423c4f2401182da0042016c7ad0009008e1fc801504de46e2008c0050c42187c389804b008e07f402680110a3a202c153830f006a393c0114011800a1c4c310804b003a013400884ff09f2140c3d681e909c2393c00a8f4b1c69004602484af00de00143898621009600441f0802d003a145c0be80351c6a2dfc3758b8080970124257800504ca087c002861f02dd00b6002861f0e2607cc27780050c42187c389804b0086013401a81fd1c6a00b440582a7061e393c00a4035809212bc00287130c420044026806f07f200d486984e102960b8a021c31104ea434c09a402d800a13bc00e8621009600840028043005a1eb41cb8014809b1b2c931404b800a0124257821f04c9012602480050d92498a024c0050092187c132804b02da087a025c16f000900461899233050a0f440084049800a188438980e10a06001c13a4039803a25fc01bc1e91d0d006600687bf04120ed49de90710c3a0a5200bc005002e002c01b80190e0600e201bc0170016007454b876123ce2a6a00cc0170016001400c8aab006e))) (q (ReplayFast.packedGroup 4 0x2417f8247007e0062004c00500021c4c4058fbb061e4ba472780030a3a479c112832d03fe0c5c0208ad91c9e0f4c86c8fd9031e425a003c6092786390a000c00d0a4200b4015800f000a001c009861d004a007400480110e26012c00b873103d21cf400081a50f56198c380855d09a1000601880011d0e094412990b100924332016c02b000a001c009861d004a0074004808103aa00da015c52100120014003861d004a004401484b5002a003c00e802d0e26012c01581dd006600d40a78b89005e2cea01ac0050e26003c003804b0c3a2ca40178b1a8067413c10e915a805f004401486630e02002400a8005001e001c00e861d005a009425a8713009600ac0ee873107120bc445b855305c208bc9088046805700a40fa8b53166637d4331879880274ba44bf8136800f015400383530a41001e00e8011000a003c0fe801302da00240168007005608940f483271c9e0c5c18980350996390403581a8805738d417f8a211b760ccc0548066800f1be40b6831303d200a400a803b231e12d47278327000e36ec19b85e90566064c2d58677099615f47058ab68027001400e800f03fa0044389801305fe14840f9802b065e0dc44bf8503099638d410f803a805700143898221044e177c37e83851e722792009c2250655003e01e80048017) (q (ReplayFast.packedGroup 3 0x87a004c001000a000c4bf801d0a3a0044389800d23ce002400d874b24c616640138f7900ed00260008005001a479c389830f000625fc018880b0a3a38d401d80090045003600e9233000625fc018801105fe38d400688fb00020044002862705961474114803b002a00a400e8713061e000c4bf80311016007c13e83930a0e10e402b800701a215e48dc821f196e05cc33e819d03050036001897f003a00c400882ff1c6a00ec004c003000a1c4c00680010c3a07cc4bf851d08720022006c00500021c4c30e81f3000625fc2ee80099fd6087a001c333000a000400e8713061e202c28e801104264ba472780150006) (ReplayFast.packedGroup 1 0x50262002c001800900b60004002897f0e26147400883930ee205142ef80210c4e009400386011fe2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38882 : (runProg 6 (evenMask 217) (s38882,get4 s38882 0) p38882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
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
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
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
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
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
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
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
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h100 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7173,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),Z4576,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u100 100),Z5295,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2640 116),Z6281,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z161,Z3775,(R Z7311 u95 95),Z161⟩,⟨Z1081,(R Z4782 u76 76),Z1081,Z1081⟩,⟨Z1976,(R Z5509 u100 100),Z1976,Z1976⟩,⟨Z2828,Z6773,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),(R Z3995 u76 76),Z7494,(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),(R Z4901 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2175 108),Z5633,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z641,Z4342,(R Z7698 u95 95),Z641⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5153 u84 84),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u127 Z2430 127),(R Z5730 u38 38),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3380,Z7047,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3632,Z7197,(R u65 Z22 65)⟩,⟨(R u90 Z899 90),Z4636,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5435,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2703 116),(R Z6549 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3809,Z7370,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z4818 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z5530 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2860 127),Z6806,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4038 u76 76),Z7539,(R u1 Z401 1)⟩,⟨(R u121 Z1280 121),(R (R Z5091 u38 38) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R (R Z5658 u38 38) u100 100),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6912,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z667 14),Z4400,(R Z7751 u28 28),(R u14 Z667 14)⟩,⟨Z1574,(R Z5190 u84 84),Z1574,Z1574⟩,⟨Z2489,Z5769,Z2489,Z2489⟩,⟨Z3437,Z7071,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R Z7238 u28 28),(R u1 Z39 1)⟩,⟨Z956,Z4699,Z956,Z956⟩,⟨(R Z1894 u38 38),(R Z5452 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2744,Z6728,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z304 7),Z3840,Z7416,(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z5568,Z2058,Z2058⟩,⟨(R Z2902 u64 64),Z6832,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4160 u84 84),(R Z7592 u28 28),(R u90 Z476 90)⟩,⟨(R Z1363 u28 28),(R Z5111 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2330,(R (R Z5678 u100 100) u107 107),Z2330,Z2330⟩,⟨(R u126 Z3207 126),Z6940,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4472 u38 38) u100 100),Z7809,(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5228,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5821,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3489,Z7099,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7275,Z88⟩,⟨Z1044,(R (R Z4760 u76 76) u84 84),Z1044,Z1044⟩,⟨Z1956,(R Z5479 u107 107),Z1956,Z1956⟩,⟨(R u62 Z2781 62),Z6749,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3877,(R Z7450 u28 28),(R u71 Z328 71)⟩,⟨Z1197,(R Z4861 u76 76),Z1197,Z1197⟩,⟨(R u57 Z2099 57),(R Z5595 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2939 57),Z6860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4216,(R Z7645 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1393 u95 95),(R (R Z5130 u84 84) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2377 126),(R Z5699 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨Z794,(R Z4508 u100 100),Z794,Z794⟩,⟨Z1712,(R Z5251 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2598 116),Z6003,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3525,(R Z7138 u95 95),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3608,Z7177,(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4592 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z5308,Z1768,Z1768⟩,⟨(R u116 Z2645 116),(R Z6311 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z165,Z3782,Z7326,Z165⟩,⟨Z1098,(R Z4803 u76 76),Z1098,Z1098⟩,⟨(R u7 Z1986 7),Z5517,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,Z6785,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z364 71),(R Z4012 u76 76),Z7504,(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5061 u84 84) u100 100),Z1235,Z1235⟩,⟨Z2200,Z5639,Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4354,Z7712,(R Z649 u78 78)⟩,⟨(R u62 Z1504 62),(R (R Z5159 u84 84) u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u127 Z2443 127),(R Z5741 u38 38),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7205 u28 28),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4655,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u107 107),Z5439,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6619,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z247,Z3824,Z7383,Z247⟩,⟨(R Z1126 u94 94),(R Z4822 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5540 u38 38),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2865 127),Z6811,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4131 u84 84),Z7552,(R u65 Z421 65)⟩,⟨(R u90 Z1328 90),(R Z5096 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5664 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6921,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u14 Z678 14),Z4408,(R Z7762 u28 28),(R u14 Z678 14)⟩,⟨Z1606,Z5212,Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z5777,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3446,Z7075,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7249 u28 28),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),Z4712,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1903,(R Z5460 u38 38),Z1903,Z1903⟩,⟨Z2757,Z6734,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),Z3859,Z7427,(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z4842 u76 76) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z5579,Z2076,Z2076⟩,⟨(R u116 Z2910 116),(R (R Z6839 u28 28) u95 95),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z496,(R Z4172 u84 84),(R Z7599 u95 95),Z496⟩,⟨Z1369,(R (R Z5116 u38 38) u84 84),Z1369,Z1369⟩,⟨(R Z2342 u125 125),(R Z5683 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z6949 u28 28),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4483 u100 100),Z7824,(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),Z5233,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 Z2548 121),Z5835,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3501,Z7104,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,Z7294,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R Z4764 u76 76) u84 84),Z1054,Z1054⟩,⟨Z1961,Z5488,Z1961,Z1961⟩,⟨(R u126 Z2800 126),(R Z6754 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3895 u76 76),Z7461,(R u71 Z332 71)⟩,⟨Z1201,(R (R Z4872 u76 76) u107 107),Z1201,Z1201⟩,⟨(R u121 Z2126 121),(R Z5604 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2944 57),Z6866,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z551,Z4240,Z7660,Z551⟩,⟨(R u90 Z1433 90),(R (R Z5134 u84 84) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2388 126),(R Z5705 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R Z7002 u95 95),Z3339,Z3339⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4524 u38 38),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1738 u38 38),(R Z5255 u100 100),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2611 u122 122),Z6031,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3545,Z7146,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7182,(R u1 Z14 1)⟩,⟨Z859,(R Z4603 u107 107),Z859,Z859⟩,⟨Z1776,Z5421,Z1776,Z1776⟩,⟨(R u116 Z2649 116),(R Z6411 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3787,Z7337,(R (R Z190 u84 84) u100 100)⟩,⟨Z1103,(R Z4809 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5522 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u63 63),Z6790,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4020 u76 76),Z7514,(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5066 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2207,Z5647,Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z6900,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4362,(R (R Z7736 u28 28) u95 95),(R u14 Z654 14)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5170 u84 84),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5750 u38 38),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3415,Z7060,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7210,(R u65 Z31 65)⟩,⟨Z926,Z4680,Z926,Z926⟩,⟨Z1831,(R Z5444 u100 100),Z1831,Z1831⟩,⟨Z2722,Z6716,Z2722,Z2722⟩⟩,⟨⟨Z289,Z3828,(R Z7401 u28 28),Z289⟩,⟨(R u7 Z1132 7),(R Z4828 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R Z5556 u107 107),Z2036,Z2036⟩,⟨Z2874,Z6818,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4142 u84 84) u100 100),Z7572,(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5100 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2313,(R Z5668 u100 100),Z2313,Z2313⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6925,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4423 u100 100),(R Z7777 u95 95),(R u7 Z713 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5216,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),(R Z5793 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R Z7254 u28 28),(R u65 Z64 65)⟩,⟨Z973,(R (R Z4751 u76 76) u84 84),Z973,Z973⟩,⟨Z1920,Z5466,Z1920,Z1920⟩,⟨(R Z2766 u125 125),(R Z6739 u95 95),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z3863,Z7437,(R u71 Z319 71)⟩,⟨Z1182,(R (R Z4846 u76 76) u100 100),Z1182,Z1182⟩,⟨Z2080,(R (R Z5587 u38 38) u100 100),Z2080,Z2080⟩,⟨(R u116 Z2917 116),(R Z6843 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z514,(R Z4179 u84 84),Z7612,Z514⟩,⟨Z1377,(R Z5120 u84 84),Z1377,Z1377⟩,⟨(R Z2347 u125 125),(R Z5688 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,(R Z6961 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z761 14),(R Z4490 u100 100),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1694 65),Z5240,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z5858,Z2560,Z2560⟩,⟨Z3509,Z7120,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7299,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,(R Z4770 u76 76),Z1070,Z1070⟩,⟨Z1966,Z5495,Z1966,Z1966⟩,⟨(R u126 Z2809 126),Z6759,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),Z3918,Z7468,(R u7 Z336 7)⟩,⟨Z1210,(R Z4885 u76 76),Z1210,Z1210⟩,⟨(R Z2157 u44 44),Z5613,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2955 121),Z6873,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4320,Z7673,(R (R Z571 u28 28) u44 44)⟩,⟨Z1458,(R (R (R Z5139 u38 38) u84 84) u107 107),Z1458,Z1458⟩,⟨Z2402,(R Z5713 u38 38),Z2402,Z2402⟩,⟨Z3353,Z7016,Z3353,Z3353⟩⟩,⟨⟨Z811,(R Z4540 u38 38),Z811,Z811⟩,⟨Z1755,(R Z5265 u38 38),Z1755,Z1755⟩,⟨Z2630,Z6173,Z2630,Z2630⟩,⟨Z3550,Z7152,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7192 u28 28),(R u1 Z18 1)⟩,⟨Z887,(R Z4614 u107 107),Z887,Z887⟩,⟨Z1787,(R Z5431 u100 100),Z1787,Z1787⟩,⟨Z2665,Z6447,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R Z7356 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R (R Z4814 u76 76) u100 100),Z1109,Z1109⟩,⟨(R u71 Z2007 71),(R Z5526 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,(R Z6796 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z387,(R Z4030 u76 76),(R Z7525 u28 28),Z387⟩,⟨(R u121 Z1274 121),(R Z5071 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),(R (R (R Z5654 u38 38) u100 100) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6907 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4380 u38 38),(R Z7745 u28 28),(R u14 Z658 14)⟩,⟨Z1558,(R Z5181 u84 84),Z1558,Z1558⟩,⟨(R u108 Z2481 108),Z5761,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3427,Z7065,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z35,Z3658,Z7221,Z35⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5448 u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2738,Z6723,Z2738,Z2738⟩⟩,⟨⟨Z296,Z3833,Z7406,Z296⟩,⟨(R u7 Z1141 7),(R Z4833 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),Z5563,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2894,Z6823,Z2894,Z2894⟩⟩,⟨⟨Z440,(R (R Z4148 u38 38) u84 84),(R (R Z7588 u28 28) u95 95),Z440⟩,⟨Z1355,(R Z5105 u84 84),Z1355,Z1355⟩,⟨Z2320,(R (R Z5674 u100 100) u107 107),Z2320,Z2320⟩,⟨(R u62 Z3191 62),(R Z6936 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4455,Z7797,(R u7 Z720 7)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5222,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2522 57),(R Z5809 u107 107),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3470,Z7090,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z7267,(R u65 Z68 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1952,Z5471,Z1952,Z1952⟩,⟨(R Z2771 u125 125),Z6743,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3873,(R Z7445 u28 28),(R u71 Z324 71)⟩,⟨Z1191,(R (R Z4853 u38 38) u76 76),Z1191,Z1191⟩,⟨(R u57 Z2086 57),(R Z5591 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2934 57),(R Z6850 u95 95),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z531,(R Z4205 u100 100),Z7622,Z531⟩,⟨(R Z1389 u95 95),(R Z5125 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5694 u100 100),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3322,(R Z6982 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u14 Z774 14),(R Z4499 u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1701 65),(R (R Z5247 u38 38) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,Z5957,Z2585,Z2585⟩,⟨Z3519,(R Z7129 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z156,Z3760,Z7307,Z156⟩,⟨Z1075,(R Z4777 u76 76),Z1075,Z1075⟩,⟨Z1972,Z5501,Z1972,Z1972⟩,⟨(R u126 Z2816 126),Z6767,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z3982 u76 76),Z7476,(R u7 Z340 7)⟩,⟨Z1223,(R Z4891 u76 76),Z1223,Z1223⟩,⟨(R u108 Z2164 108),(R Z5622 u107 107),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2962 121),Z6886,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z606 14),Z4332,(R Z7689 u28 28),(R u14 Z606 14)⟩,⟨Z1470,(R (R Z5146 u38 38) u84 84),Z1470,Z1470⟩,⟨Z2423,(R (R Z5721 u38 38) u107 107),Z2423,Z2423⟩,⟨Z3372,Z7038,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),(R Z4556 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),(R Z5280 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2634 u52 52),Z6203,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3579,Z7158,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7174,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4580,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨(R u116 Z2642 116),Z6299,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z162,Z3776,Z7314,Z162⟩,⟨Z1082,(R Z4800 u76 76),Z1082,Z1082⟩,⟨Z1977,Z5511,Z1977,Z1977⟩,⟨Z2829,Z6774,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),(R Z3996 u76 76),Z7495,(R u71 Z361 71)⟩,⟨Z1232,(R Z5058 u84 84),Z1232,Z1232⟩,⟨(R u108 Z2177 108),Z5634,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z644,Z4344,(R Z7699 u95 95),Z644⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5154 u84 84),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u127 Z2435 127),(R Z5734 u38 38),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3382,Z7048,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,Z7202,(R u65 Z23 65)⟩,⟨(R u90 Z907 90),Z4644,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1814 u100 100),Z5436,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6551 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,Z7371,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z4819 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R Z5535 u38 38),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2862 127),Z6807,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4042 u76 76),Z7540,(R u1 Z402 1)⟩,⟨(R u90 Z1316 90),(R Z5092 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R (R Z5659 u38 38) u100 100),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6918,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z673 14),Z4403,(R Z7753 u28 28),(R u14 Z673 14)⟩,⟨(R Z1577 u63 63),Z5209,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u108 Z2491 108),Z5770,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3439,(R Z7072 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7241,(R u1 Z41 1)⟩,⟨Z958,Z4703,Z958,Z958⟩,⟨Z1897,(R Z5454 u38 38),Z1897,Z1897⟩,⟨Z2748,Z6731,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z305 7),Z3841,Z7417,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z4839 u76 76) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z5569,Z2070,Z2070⟩,⟨(R (R Z2904 u52 52) u64 64),Z6833,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4162 u84 84),(R Z7594 u28 28),(R u90 Z486 90)⟩,⟨(R Z1364 u28 28),(R Z5112 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,(R Z5680 u100 100),Z2332,Z2332⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6941,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4474 u100 100),Z7811,(R u71 Z736 71)⟩,⟨Z1659,Z5230,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z5826,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3491,Z7100,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,Z7278,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R (R Z4761 u76 76) u84 84),Z1046,Z1046⟩,⟨Z1957,Z5484,Z1957,Z1957⟩,⟨(R u62 Z2783 62),Z6750,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3878,(R Z7452 u28 28),(R u71 Z329 71)⟩,⟨Z1198,(R Z4862 u76 76),Z1198,Z1198⟩,⟨(R u121 Z2115 121),(R Z5596 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),Z6862,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4220 u107 107),(R Z7646 u28 28),(R Z545 u107 107)⟩,⟨(R u90 Z1421 90),(R (R Z5131 u84 84) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2380 126),(R Z5700 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3333,(R Z6994 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z804,(R Z4516 u38 38),Z804,Z804⟩,⟨Z1726,(R Z5252 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2599 116),Z6005,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3528,(R Z7139 u95 95),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,(R Z7178 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R Z4594 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z5310,Z1770,Z1770⟩,⟨(R u116 Z2646 116),Z6329,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z166,Z3783,Z7332,Z166⟩,⟨Z1100,(R Z4805 u76 76),Z1100,Z1100⟩,⟨(R u7 Z1987 7),Z5518,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2846 u63 63),Z6786,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4014 u76 76) u107 107),Z7506,(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),(R (R Z5062 u38 38) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,Z5641,Z2202,Z2202⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4356,Z7713,(R Z650 u78 78)⟩,⟨(R u62 Z1509 62),(R (R Z5162 u84 84) u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2449 u107 107),(R Z5745 u38 38),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7207,(R u65 Z28 65)⟩,⟨Z917,Z4660,Z917,Z917⟩,⟨Z1819,Z5440,Z1819,Z1819⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6713,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u14 Z261 14),Z3825,Z7385,(R u14 Z261 14)⟩,⟨(R Z1127 u94 94),(R Z4823 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5544,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2866 127),Z6812,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4132 u84 84),Z7558,(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5097 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2295,(R Z5665 u100 100),Z2295,Z2295⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6922 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z705,Z4412,(R Z7770 u95 95),Z705⟩,⟨Z1614,(R Z5213 u107 107),Z1614,Z1614⟩,⟨(R Z2504 u128 128),Z5781,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3447,Z7076,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7250 u28 28),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),Z4716,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1905,(R Z5461 u38 38),Z1905,Z1905⟩,⟨Z2758,Z6735,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),Z3860,Z7428,(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R (R Z4843 u76 76) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2077 u100 100),Z5581,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u116 Z2911 116),(R Z6840 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z499,(R Z4176 u84 84),Z7605,Z499⟩,⟨Z1370,(R Z5117 u84 84),Z1370,Z1370⟩,⟨(R Z2344 u125 125),(R Z5684 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z6950 u95 95),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4484 u100 100),Z7826,(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5235 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z5845,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3503,Z7110,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,Z7295,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1058,(R (R Z4765 u76 76) u84 84),Z1058,Z1058⟩,⟨Z1962,Z5490,Z1962,Z1962⟩,⟨(R u126 Z2803 126),Z6756,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3903 u84 84),Z7462,(R u71 Z333 71)⟩,⟨Z1203,(R Z4879 u76 76),Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5606 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6868,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,Z4244,Z7661,Z557⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5135 u84 84) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),(R (R Z5708 u38 38) u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3341,(R Z7003 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R Z808 u78 78),(R Z4528 u38 38),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1743,(R Z5256 u100 100),Z1743,Z1743⟩,⟨Z2613,Z6103,Z2613,Z2613⟩,⟨Z3546,Z7147,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7188,(R u1 Z15 1)⟩,⟨Z864,(R Z4608 u107 107),Z864,Z864⟩,⟨Z1777,Z5424,Z1777,Z1777⟩,⟨Z2651,(R Z6415 u95 95),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3789,(R Z7343 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1105,(R Z4810 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R Z5523 u100 100) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u63 63),Z6793,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4022 u76 76),Z7515,(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5067 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2208,Z5648,Z2208,Z2208⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6901,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u14 Z655 14),Z4364,(R Z7741 u28 28),(R u14 Z655 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5173 u84 84),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5755 u107 107),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3422,Z7061,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7217 u28 28),(R u65 Z32 65)⟩,⟨Z928,Z4682,Z928,Z928⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5445 u100 100) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2725,Z6718,Z2725,Z2725⟩⟩,⟨⟨Z292,Z3829,(R Z7402 u95 95),Z292⟩,⟨(R u7 Z1135 7),(R Z4830 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,(R Z5557 u107 107),Z2038,Z2038⟩,⟨Z2878,(R Z6819 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4143 u84 84) u100 100),(R Z7578 u28 28),(R u65 Z430 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5102 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2316,(R Z5669 u100 100),Z2316,Z2316⟩,⟨(R u62 Z3181 62),Z6926,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4442,(R Z7782 u95 95),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5218,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2516 57),(R Z5794 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3456,Z7084,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7258 u95 95),(R u65 Z65 65)⟩,⟨Z976,(R (R Z4753 u76 76) u84 84),Z976,Z976⟩,⟨Z1921,Z5467,Z1921,Z1921⟩,⟨(R Z2767 u125 125),Z6740,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z3864,Z7438,(R u71 Z320 71)⟩,⟨Z1183,(R (R Z4847 u76 76) u100 100),Z1183,Z1183⟩,⟨(R Z2081 u100 100),(R Z5588 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2920,(R Z6845 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z515,(R Z4184 u84 84),Z7613,Z515⟩,⟨Z1381,(R Z5121 u84 84),Z1381,Z1381⟩,⟨Z2348,(R Z5689 u100 100),Z2348,Z2348⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z770 14),(R Z4492 u100 100),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u65 Z1695 65),Z5243,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2581 u52 52),Z5860,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3512,Z7121,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7300,Z141⟩,⟨Z1072,(R Z4771 u76 76),Z1072,Z1072⟩,⟨Z1968,Z5496,Z1968,Z1968⟩,⟨(R u126 Z2812 126),Z6761,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3939 u107 107),Z7469,(R u7 Z337 7)⟩,⟨Z1212,(R Z4886 u76 76),Z1212,Z1212⟩,⟨(R Z2159 u44 44),Z5615,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z2956 121),Z6875,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4322 u100 100),Z7675,(R (R Z572 u28 28) u44 44)⟩,⟨Z1461,(R (R Z5141 u38 38) u84 84),Z1461,Z1461⟩,⟨Z2408,(R Z5714 u38 38),Z2408,Z2408⟩,⟨Z3355,Z7017,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R Z4542 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5266 u38 38),Z1756,Z1756⟩,⟨Z2631,Z6175,Z2631,Z2631⟩,⟨Z3572,Z7153,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z7194,(R u65 Z19 65)⟩,⟨(R Z888 u26 26),(R Z4616 u107 107),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1788,(R Z5432 u38 38),Z1788,Z1788⟩,⟨(R u116 Z2693 116),(R Z6493 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R Z7357 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z4815 u38 38) u76 76),Z1112,Z1112⟩,⟨(R u71 Z2010 71),(R Z5527 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,Z6798,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z389 1),(R Z4031 u76 76),(R Z7526 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5088 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),(R (R Z5655 u38 38) u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6909,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4386 u107 107),(R Z7747 u28 28),(R u14 Z663 14)⟩,⟨Z1559,(R Z5185 u84 84),Z1559,Z1559⟩,⟨Z2482,Z5764,Z2482,Z2482⟩,⟨Z3428,Z7068,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7222,(R u1 Z36 1)⟩,⟨Z941,Z4695,Z941,Z941⟩,⟨Z1871,(R Z5449 u100 100),Z1871,Z1871⟩,⟨Z2740,Z6724,Z2740,Z2740⟩⟩,⟨⟨(R Z297 u78 78),Z3835,Z7411,(R Z297 u78 78)⟩,⟨(R u7 Z1143 7),(R Z4834 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u38 38),Z5564,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6826,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z451 14),(R Z4152 u84 84),(R Z7589 u28 28),(R u14 Z451 14)⟩,⟨Z1358,(R (R Z5106 u84 84) u107 107),Z1358,Z1358⟩,⟨Z2321,(R (R Z5675 u100 100) u107 107),Z2321,Z2321⟩,⟨(R u62 Z3192 62),(R Z6937 u95 95),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4456,Z7798,(R u7 Z722 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5223 u100 100),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2530,(R Z5811 u107 107),Z2530,Z2530⟩,⟨Z3471,Z7092,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7269,(R u65 Z69 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4757 u38 38) u76 76) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1953,(R Z5476 u107 107),Z1953,Z1953⟩,⟨Z2772,Z6745,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),Z3874,(R Z7446 u28 28),(R u71 Z325 71)⟩,⟨Z1193,(R (R Z4855 u38 38) u76 76),Z1193,Z1193⟩,⟨(R u57 Z2089 57),(R Z5592 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),Z6856,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4206 u100 100),Z7624,(R Z540 u76 76)⟩,⟨(R Z1390 u95 95),(R (R (R Z5127 u38 38) u84 84) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u62 Z2360 62),(R Z5695 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3323,(R Z6983 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z775,(R Z4502 u100 100),Z775,Z775⟩,⟨(R u65 Z1703 65),(R Z5248 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u52 52),Z5959,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3521,(R Z7130 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z158,Z3762,Z7308,Z158⟩,⟨Z1076,(R Z4779 u76 76),Z1076,Z1076⟩,⟨Z1973,Z5503,Z1973,Z1973⟩,⟨(R u126 Z2818 126),(R Z6769 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3984 u76 76),Z7478,(R u7 Z341 7)⟩,⟨Z1228,(R Z4894 u76 76),Z1228,Z1228⟩,⟨(R u108 Z2166 108),(R Z5623 u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4334 u107 107),(R Z7690 u28 28),(R u14 Z609 14)⟩,⟨Z1472,(R Z5149 u84 84),Z1472,Z1472⟩,⟨(R Z2425 u63 63),(R (R Z5722 u38 38) u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3373,(R Z7043 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z825 1),Z4560,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u100 100),(R Z5282 u107 107),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2635 u52 52),Z6245,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3589,Z7160,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7175,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4584,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1766,Z5304,Z1766,Z1766⟩,⟨(R u116 Z2643 116),Z6307,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z163,Z3778,Z7320,Z163⟩,⟨Z1086,(R (R Z4801 u76 76) u100 100),Z1086,Z1086⟩,⟨(R u7 Z1981 7),Z5513,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,Z6781,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4002 u76 76) u100 100),Z7501,(R u71 Z362 71)⟩,⟨(R Z1233 u84 84),(R Z5059 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2180,Z5635,Z2180,Z2180⟩,⟨Z3018,(R Z6892 u95 95),Z3018,Z3018⟩⟩,⟨⟨(R Z646 u78 78),Z4348,Z7705,(R Z646 u78 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5155 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2437 127),(R Z5739 u38 38),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3384,Z7050,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7203,(R u65 Z25 65)⟩,⟨(R u90 Z908 90),Z4652,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5437,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6611,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3822,Z7377,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4820 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5538 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,(R Z6808 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),(R Z4044 u76 76),Z7546,(R u65 Z415 65)⟩,⟨(R u90 Z1317 90),(R Z5094 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R (R Z5660 u38 38) u100 100),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6919,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z675 14),Z4404,(R Z7754 u28 28),(R u14 Z675 14)⟩,⟨(R Z1578 u63 63),(R Z5210 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u108 Z2493 108),Z5771,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3443,(R Z7073 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7242,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z4704,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1898,(R Z5457 u38 38),Z1898,Z1898⟩,⟨Z2749,Z6732,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z306 7),Z3854,Z7418,(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z5570,Z2071,Z2071⟩,⟨(R u116 Z2905 116),Z6834,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4164 u84 84),(R Z7596 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1365 u28 28),(R Z5113 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,(R Z5681 u100 100),Z2334,Z2334⟩,⟨(R u127 Z3254 127),Z6943,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4478 u100 100) u107 107),Z7818,(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5231,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),Z5830,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,Z7280,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R (R Z4762 u76 76) u84 84),Z1047,Z1047⟩,⟨Z1959,Z5485,Z1959,Z1959⟩,⟨(R u62 Z2787 62),Z6751,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),Z3879,(R Z7454 u95 95),(R u71 Z330 71)⟩,⟨Z1199,(R Z4864 u76 76),Z1199,Z1199⟩,⟨(R u121 Z2117 121),(R Z5598 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2942 57),Z6863,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z547,Z4224,(R Z7647 u28 28),Z547⟩,⟨(R u90 Z1424 90),(R (R Z5132 u84 84) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2382 126),(R Z5702 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3335,(R Z6995 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4518 u38 38) u107 107),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1734 u38 38),(R Z5253 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2602 116),Z6007,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3531,(R Z7140 u95 95),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R Z7179 u95 95),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4596 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z5418,Z1771,Z1771⟩,⟨(R u116 Z2647 116),Z6405,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3784,(R Z7333 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1101,(R Z4806 u76 76),Z1101,Z1101⟩,⟨(R u7 Z1990 7),Z5519,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,Z6787,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4016 u76 76) u107 107),(R Z7512 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1253 57),(R Z5063 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2204,Z5643,Z2204,Z2204⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,Z4358,(R (R Z7734 u28 28) u95 95),Z651⟩,⟨(R u62 (R u14 Z1510 14) 62),(R (R Z5163 u84 84) u107 107),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2454,(R Z5747 u38 38),Z2454,Z2454⟩,⟨Z3390,(R Z7058 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z7208,(R u65 Z29 65)⟩,⟨Z921,Z4668,Z921,Z921⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6714,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u14 Z264 14),Z3826,Z7387,(R u14 Z264 14)⟩,⟨(R Z1128 u94 94),(R Z4824 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,Z5549,Z2024,Z2024⟩,⟨(R u127 Z2868 127),Z6813,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4136 u84 84),Z7567,(R u65 Z424 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5098 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2304,(R Z5666 u100 100),Z2304,Z2304⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6923 u95 95),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4416,(R Z7773 u95 95),(R u7 Z707 7)⟩,⟨Z1620,Z5214,Z1620,Z1620⟩,⟨Z2507,Z5784,Z2507,Z2507⟩,⟨Z3451,Z7077,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7251 u28 28),(R u65 Z62 65)⟩,⟨Z969,Z4722,Z969,Z969⟩,⟨Z1914,(R Z5462 u38 38),Z1914,Z1914⟩,⟨Z2761,Z6737,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R Z7434 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z4844 u76 76) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),Z5582,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2914,(R Z6841 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z500,(R Z4177 u84 84),Z7607,Z500⟩,⟨Z1375,(R (R Z5118 u84 84) u107 107),Z1375,Z1375⟩,⟨(R Z2345 u125 125),(R Z5685 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),Z6953,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z754 u95 95),(R Z4486 u100 100),Z7834,(R Z754 u95 95)⟩,⟨(R u65 Z1689 65),(R Z5236 u38 38),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),Z5850,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R Z7297 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,(R (R Z4766 u76 76) u84 84),Z1064,Z1064⟩,⟨Z1963,Z5491,Z1963,Z1963⟩,⟨(R u126 Z2806 126),Z6757,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z334,Z3914,Z7463,Z334⟩,⟨Z1205,(R Z4883 u76 76),Z1205,Z1205⟩,⟨(R Z2131 u107 107),Z5609,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2946 57),Z6869,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4248,Z7667,(R (R Z569 u28 28) u44 44)⟩,⟨Z1447,(R (R Z5136 u84 84) u100 100),Z1447,Z1447⟩,⟨(R Z2396 u78 78),(R Z5709 u38 38),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨(R Z809 u76 76),(R Z4532 u38 38),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,(R Z5263 u38 38),Z1744,Z1744⟩,⟨Z2626,Z6149,Z2626,Z2626⟩,⟨Z3547,Z7149,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z7189,(R u1 Z16 1)⟩,⟨Z877,(R Z4610 u107 107),Z877,Z877⟩,⟨Z1779,Z5427,Z1779,Z1779⟩,⟨Z2656,Z6423,Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3792,Z7347,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1106,(R Z4811 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5524 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z6794,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z370 71),(R Z4024 u76 76),(R (R Z7522 u28 28) u95 95),(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5069 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2209,Z5650,Z2209,Z2209⟩,⟨(R u121 Z3046 121),Z6902,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4374 u100 100),(R Z7742 u28 28),(R u14 Z656 14)⟩,⟨Z1554,(R Z5175 u84 84),Z1554,Z1554⟩,⟨(R Z2478 u64 64),(R Z5757 u107 107),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3424,Z7062,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3654,Z7219,(R u65 Z33 65)⟩,⟨Z932,Z4684,Z932,Z932⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5446 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2726,Z6719,Z2726,Z2726⟩⟩,⟨⟨(R Z294 u78 78),Z3830,Z7404,(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R Z4831 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z5559,Z2047,Z2047⟩,⟨Z2881,Z6821,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4144 u84 84) u100 100),Z7581,(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5103 u84 84) u100 100),Z1341,Z1341⟩,⟨Z2318,(R Z5670 u100 100),Z2318,Z2318⟩,⟨(R u62 Z3182 62),Z6927,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4444,(R Z7784 u95 95),(R u7 Z716 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5219,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5799 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,Z7088,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7259 u95 95),(R u65 Z66 65)⟩,⟨Z982,(R (R Z4754 u76 76) u84 84),Z982,Z982⟩,⟨Z1923,Z5468,Z1923,Z1923⟩,⟨(R Z2769 u125 125),Z6741,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3866,Z7441,(R u71 Z321 71)⟩,⟨Z1184,(R (R Z4849 u38 38) u76 76),Z1184,Z1184⟩,⟨(R Z2082 u100 100),(R (R Z5589 u100 100) u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u116 Z2923 116),(R Z6847 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z518,Z4196,Z7618,Z518⟩,⟨Z1387,(R Z5123 u84 84),Z1387,Z1387⟩,⟨(R u62 Z2351 62),(R Z5690 u100 100),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z771 14),(R Z4494 u100 100),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1698 65),Z5244,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2582 u52 52),Z5864,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3515,Z7122,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z152,Z3757,Z7301,Z152⟩,⟨Z1073,(R (R Z4772 u76 76) u100 100),Z1073,Z1073⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R u126 Z2813 126),Z6764,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3978 u76 76) u84 84),Z7471,(R u7 Z338 7)⟩,⟨Z1217,(R Z4887 u76 76),Z1217,Z1217⟩,⟨(R Z2162 u44 44),(R Z5618 u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z599,(R Z4324 u100 100),Z7677,Z599⟩,⟨Z1464,(R (R Z5142 u38 38) u84 84),Z1464,Z1464⟩,⟨Z2412,(R Z5715 u38 38),Z2412,Z2412⟩,⟨Z3357,Z7022,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z817 1),(R Z4544 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5270,Z1757,Z1757⟩,⟨Z2632,(R Z6193 u28 28),Z2632,Z2632⟩,⟨Z3574,Z7155,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,Z7195,(R u65 Z20 65)⟩,⟨(R u90 Z895 90),Z4624,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1790,Z5433,Z1790,Z1790⟩,⟨(R u116 Z2694 116),(R Z6495 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R Z7359 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z4816 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2012 71),(R Z5528 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2856 127),Z6799,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4034 u76 76),(R Z7530 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5089 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2280 108),(R (R Z5656 u38 38) u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u121 Z3059 121),Z6910,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4392,(R Z7748 u28 28),(R u14 Z664 14)⟩,⟨Z1564,(R Z5187 u84 84),Z1564,Z1564⟩,⟨(R u108 Z2485 108),Z5766,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3430,Z7069,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z7228 u28 28),(R u1 Z37 1)⟩,⟨Z942,Z4696,Z942,Z942⟩,⟨Z1888,(R Z5450 u100 100),Z1888,Z1888⟩,⟨Z2741,Z6725,Z2741,Z2741⟩⟩,⟨⟨(R Z298 u78 78),Z3837,(R Z7413 u28 28),(R Z298 u78 78)⟩,⟨(R u7 Z1145 7),(R Z4835 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u38 38),Z5566,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6829 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4154 u84 84) u107 107),(R Z7590 u28 28),(R u14 Z453 14)⟩,⟨Z1359,(R Z5107 u84 84),Z1359,Z1359⟩,⟨Z2323,(R (R Z5676 u100 100) u107 107),Z2323,Z2323⟩,⟨(R u62 Z3193 62),Z6938,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4462,Z7800,(R u7 Z723 7)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z5224 u38 38),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2535 121),(R Z5814 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,Z7096,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7272,(R u65 Z70 65)⟩,⟨Z1023,(R (R Z4758 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1954,(R Z5477 u107 107),Z1954,Z1954⟩,⟨(R u62 Z2774 62),Z6747,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z326 71),Z3875,(R Z7447 u28 28),(R u71 Z326 71)⟩,⟨Z1194,(R (R Z4856 u38 38) u76 76),Z1194,Z1194⟩,⟨(R u57 Z2095 57),(R Z5593 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2937 57),Z6857,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4208 u100 100),Z7637,(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,(R (R Z5128 u84 84) u100 100),Z1391,Z1391⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5696 u100 100),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3325,Z6984,Z3325,Z3325⟩⟩,⟨⟨Z777,(R Z4504 u100 100),Z777,Z777⟩,⟨(R u65 Z1704 65),(R (R Z5249 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),Z5975,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3522,(R Z7131 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z159,Z3763,Z7309,Z159⟩,⟨Z1077,(R Z4780 u76 76),Z1077,Z1077⟩,⟨Z1974,Z5504,Z1974,Z1974⟩,⟨Z2825,(R Z6770 u95 95),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z3993 u76 76),Z7489,(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R Z4898 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2171,Z5630,Z2171,Z2171⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6888,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z615,(R Z4336 u107 107),(R Z7691 u28 28),Z615⟩,⟨Z1490,(R Z5150 u84 84),Z1490,Z1490⟩,⟨(R Z2426 u63 63),(R (R Z5723 u38 38) u107 107),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3375,Z7045,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z827 1),Z4564,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u100 100),(R Z5283 u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2637 u52 52),Z6269,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3591,Z7162,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,Z7176,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z4590 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,Z5305,Z1767,Z1767⟩,⟨(R u116 Z2644 116),(R Z6309 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z164,Z3780,(R Z7322 u28 28),Z164⟩,⟨Z1088,(R (R Z4802 u38 38) u76 76),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5514,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,(R Z6783 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4006 u38 38) u76 76),(R Z7503 u95 95),(R u71 Z363 71)⟩,⟨(R Z1234 u84 84),(R Z5060 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2187 u122 122),Z5636,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4350,Z7707,(R Z647 u78 78)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5158 u84 84) u107 107),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u127 Z2441 127),(R Z5740 u38 38),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3385,Z7053,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7204,(R u65 Z26 65)⟩,⟨(R u90 Z910 90),Z4654,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5438,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6617,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,Z7378,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R Z4821 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5539 u38 38),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,Z6810,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R Z4130 u84 84),Z7547,(R u65 Z418 65)⟩,⟨(R u90 Z1322 90),(R Z5095 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R (R Z5661 u38 38) u100 100),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6920,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z676 14),Z4407,(R Z7760 u28 28),(R u14 Z676 14)⟩,⟨(R Z1579 u63 63),(R Z5211 u38 38),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2495,Z5772,Z2495,Z2495⟩,⟨Z3445,Z7074,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7248 u28 28) u95 95),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4710,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,(R Z5458 u38 38),Z1902,Z1902⟩,⟨Z2755,Z6733,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z314 7),Z3858,Z7420,(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z4841 u76 76) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,Z5575,Z2072,Z2072⟩,⟨Z2908,Z6836,Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4171 u84 84),(R Z7598 u95 95),Z493⟩,⟨(R Z1366 u28 28),(R (R Z5115 u84 84) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2336,(R Z5682 u100 100),Z2336,Z2336⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6947,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4481 u100 100),Z7820,(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5232,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5833,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3500,Z7102,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,Z7282,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R (R Z4763 u76 76) u84 84),Z1049,Z1049⟩,⟨Z1960,Z5486,Z1960,Z1960⟩,⟨(R u62 Z2790 62),Z6753,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R Z7455 u95 95),(R u71 Z331 71)⟩,⟨Z1200,(R Z4865 u76 76),Z1200,Z1200⟩,⟨(R u121 Z2119 121),(R Z5600 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2943 57),Z6864,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z548,Z4235,(R Z7654 u95 95),Z548⟩,⟨Z1427,(R (R Z5133 u84 84) u100 100),Z1427,Z1427⟩,⟨(R u126 Z2386 126),(R Z5703 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,(R Z6996 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4520 u38 38) u107 107),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1735 u38 38),(R Z5254 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2605,Z6029,Z2605,Z2605⟩,⟨Z3534,Z7145,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7180,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4602 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5419 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2648 116),(R Z6409 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3786,(R Z7334 u95 95),(R (R Z189 u76 76) u100 100)⟩,⟨Z1102,(R Z4807 u76 76),Z1102,Z1102⟩,⟨(R u7 Z1992 7),(R (R Z5521 u38 38) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u63 63),Z6788,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4018 u76 76),(R Z7513 u95 95),(R u71 Z367 71)⟩,⟨(R u57 Z1254 57),(R (R Z5064 u84 84) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2206,Z5645,Z2206,Z2206⟩,⟨(R u57 Z3033 57),Z6898,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4360,(R (R Z7735 u28 28) u95 95),(R u14 Z653 14)⟩,⟨(R u62 Z1515 62),(R Z5169 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2463,(R Z5748 u38 38),Z2463,Z2463⟩,⟨Z3413,(R Z7059 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,Z7209,(R u65 Z30 65)⟩,⟨Z922,Z4675,Z922,Z922⟩,⟨Z1825,(R (R Z5443 u38 38) u100 100),Z1825,Z1825⟩,⟨Z2719,Z6715,Z2719,Z2719⟩⟩,⟨⟨(R Z270 u38 38),Z3827,Z7399,(R Z270 u38 38)⟩,⟨Z1129,(R (R Z4826 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2030,(R Z5552 u107 107),Z2030,Z2030⟩,⟨(R u127 Z2869 127),Z6815,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4140 u84 84),(R Z7568 u28 28),(R u65 Z427 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5099 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2310,(R Z5667 u100 100),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6924,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4422 u100 100),(R Z7776 u95 95),(R u7 Z710 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5215,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z5786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z7079,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R Z7252 u28 28),(R u65 Z63 65)⟩,⟨Z971,Z4724,Z971,Z971⟩,⟨Z1919,Z5465,Z1919,Z1919⟩,⟨Z2764,(R Z6738 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),Z3862,Z7436,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z4845 u76 76) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u100 100),Z5584,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u116 Z2916 116),(R Z6842 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z503,(R Z4178 u84 84),Z7609,Z503⟩,⟨Z1376,(R Z5119 u84 84),Z1376,Z1376⟩,⟨(R Z2346 u125 125),(R Z5687 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z6959,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z758,(R Z4488 u100 100),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5238 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,Z5855,Z2556,Z2556⟩,⟨Z3506,(R Z7118 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R Z7298 u95 95),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,(R Z4769 u76 76),Z1067,Z1067⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R u126 Z2807 126),Z6758,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),Z3915,Z7465,(R u7 Z335 7)⟩,⟨Z1207,(R Z4884 u76 76),Z1207,Z1207⟩,⟨Z2136,Z5610,Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z6871,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4316,Z7668,(R (R Z570 u28 28) u44 44)⟩,⟨Z1450,(R (R Z5138 u38 38) u84 84),Z1450,Z1450⟩,⟨Z2401,(R Z5710 u38 38),Z2401,Z2401⟩,⟨Z3352,Z7010,Z3352,Z3352⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4535 u38 38),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1746,(R Z5264 u38 38),Z1746,Z1746⟩,⟨Z2629,Z6151,Z2629,Z2629⟩,⟨Z3548,Z7151,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,Z7191,(R u1 Z17 1)⟩,⟨(R Z885 u26 26),(R Z4612 u107 107),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1782,Z5429,Z1782,Z1782⟩,⟨Z2658,Z6431,Z2658,Z2658⟩⟩,⟨⟨Z194,Z3801,(R Z7354 u28 28),Z194⟩,⟨Z1108,(R Z4813 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5525 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2853 127),Z6795,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z386,(R Z4026 u76 76),(R Z7523 u28 28),Z386⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5070 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2210 u44 44),(R (R Z5653 u38 38) u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3048 121),Z6906,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4376 u100 100),(R Z7743 u28 28),(R u14 Z657 14)⟩,⟨Z1556,(R Z5176 u84 84),Z1556,Z1556⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5759 u107 107),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3425,Z7063,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7220,(R u65 Z34 65)⟩,⟨Z938,Z4686,Z938,Z938⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5447 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2735,(R Z6721 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z295 u78 78),Z3832,Z7405,(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R Z4832 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2049,Z5562,Z2049,Z2049⟩,⟨Z2888,Z6822,Z2888,Z2888⟩⟩,⟨⟨Z436,(R (R Z4146 u38 38) u84 84),Z7582,Z436⟩,⟨Z1352,(R (R Z5104 u38 38) u84 84),Z1352,Z1352⟩,⟨Z2319,(R (R Z5673 u100 100) u107 107),Z2319,Z2319⟩,⟨(R u62 Z3183 62),Z6934,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4453,(R Z7786 u95 95),(R u7 Z719 7)⟩,⟨Z1649,Z5220,Z1649,Z1649⟩,⟨(R u57 Z2521 57),(R Z5808 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3469,Z7089,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3712,Z7265,(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4755 u76 76) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1951,Z5469,Z1951,Z1951⟩,⟨(R Z2770 u125 125),Z6742,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R (R Z7444 u28 28) u95 95),(R u71 Z322 71)⟩,⟨Z1189,(R (R Z4852 u38 38) u76 76),Z1189,Z1189⟩,⟨Z2083,(R Z5590 u100 100),Z2083,Z2083⟩,⟨(R Z2928 u128 128),(R Z6849 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z519,Z4200,Z7620,Z519⟩,⟨(R Z1388 u95 95),(R Z5124 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2354 62),(R Z5693 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z773 14),(R Z4498 u100 100),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1700 65),Z5245,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u52 52),Z5869,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3517,Z7123,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z155,Z3759,Z7302,Z155⟩,⟨Z1074,(R (R Z4773 u38 38) u76 76),Z1074,Z1074⟩,⟨Z1971,Z5499,Z1971,Z1971⟩,⟨(R u126 Z2815 126),Z6766,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3980 u76 76) u84 84),Z7474,(R u7 Z339 7)⟩,⟨Z1222,(R Z4890 u76 76),Z1222,Z1222⟩,⟨(R u108 Z2163 108),(R Z5621 u107 107),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u121 Z2961 121),Z6885,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4328 u38 38),(R (R Z7688 u28 28) u95 95),(R u14 Z602 14)⟩,⟨Z1469,(R (R Z5145 u38 38) u84 84),Z1469,Z1469⟩,⟨Z2414,(R (R Z5719 u38 38) u107 107),Z2414,Z2414⟩,⟨Z3359,Z7037,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z819 1),(R Z4548 u38 38),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,Z5275,Z1758,Z1758⟩,⟨Z2633,Z6201,Z2633,Z2633⟩,⟨Z3575,Z7157,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7196,(R u65 Z21 65)⟩,⟨Z897,Z4631,Z897,Z897⟩,⟨Z1791,(R Z5434 u107 107),Z1791,Z1791⟩,⟨(R u116 Z2697 116),(R Z6543 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,(R Z7364 u95 95),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R Z4817 u76 76) u107 107),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R Z5529 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2859 127),Z6800,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4036 u76 76),(R Z7533 u95 95),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5090 u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R Z5657 u38 38) u100 100),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3071,Z6911,Z3071,Z3071⟩⟩,⟨⟨(R u14 Z665 14),Z4396,(R Z7749 u28 28),(R u14 Z665 14)⟩,⟨Z1565,(R Z5188 u84 84),Z1565,Z1565⟩,⟨(R u108 Z2487 108),Z5768,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3434,Z7070,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7232,(R u1 Z38 1)⟩,⟨Z943,Z4698,Z943,Z943⟩,⟨(R Z1893 u38 38),(R Z5451 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2743,Z6726,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z302 7),Z3839,Z7415,(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z4836 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,Z5567,Z2055,Z2055⟩,⟨(R Z2901 u52 52),Z6831,(R Z2901 u52 52),(R Z2901 u52 52)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4156 u84 84) u107 107),(R Z7591 u28 28),(R Z464 u26 26)⟩,⟨(R Z1362 u28 28),(R Z5108 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2325,(R (R Z5677 u100 100) u107 107),Z2325,Z2325⟩,⟨(R (R u62 Z3194 62) u64 64),Z6939,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4470 u38 38) u100 100),Z7802,(R u7 Z725 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5226 u107 107),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),Z5819,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3488,(R Z7097 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z7273,(R u65 Z71 65)⟩,⟨Z1032,(R (R (R Z4759 u76 76) u84 84) u107 107),Z1032,Z1032⟩,⟨Z1955,(R Z5478 u107 107),Z1955,Z1955⟩,⟨(R u62 Z2777 62),Z6748,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3876,(R Z7448 u28 28),(R u71 Z327 71)⟩,⟨Z1195,(R (R Z4857 u38 38) u76 76),Z1195,Z1195⟩,⟨(R u57 Z2097 57),(R Z5594 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2938 57),Z6858,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4212 u38 38),(R Z7644 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1392 u95 95),(R (R (R Z5129 u84 84) u100 100) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5698 u100 100),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3326,Z6985,Z3326,Z3326⟩⟩,⟨⟨Z783,(R Z4506 u100 100),Z783,Z783⟩,⟨Z1706,(R Z5250 u100 100),Z1706,Z1706⟩,⟨(R u116 Z2590 116),Z6001,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3524,(R Z7132 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3773,(R Z7310 u28 28),Z160⟩,⟨Z1079,(R Z4781 u76 76),Z1079,Z1079⟩,⟨Z1975,Z5506,Z1975,Z1975⟩,⟨Z2826,Z6772,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),(R Z3994 u76 76),(R Z7491 u28 28),(R u7 Z343 7)⟩,⟨(R Z1230 u84 84),(R Z4899 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 Z2173 108),Z5632,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z625,Z4340,(R Z7692 u28 28),Z625⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5151 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2429,(R Z5729 u38 38),Z2429,Z2429⟩,⟨Z3378,Z7046,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),Z4571,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),Z5290,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2638 u52 52),Z6271,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3593,Z7164,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38882 ok38882)
