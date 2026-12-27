import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s34817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 1008894837821505680) (lf 119858310889516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921925) (lf 8855446081551400173658) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090855) (lf 7305631311597431685142) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 106507) (lf 622603) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 139650862661696) (lf 11611234467) (lf 11611234467)) (node (lf 119311307530437) (lf 6124985639985762959368) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800663) (lf 828759099197227040) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 116557292945492) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 9371810780636921724982) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195727) (lf 8191237149027105013768) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 1053947873035026456) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1080980466318344268) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 972885281047347212) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375437) (lf 972891882277961802) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335429) (lf 9060401163) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 94563771973676) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 9371999957110039068772) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 882806692101259286) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6346382602072256233604) (lf 15436177510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3020201997) (lf 128657088397396) (lf 3020201997) (lf 3020201997)) (node (lf 12618104422856248672326) (lf 972859992011096072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3080313) (lf 8191237162221244547104) (lf 3080313) (lf 3080313))) (node (node (lf 14161240211) (lf 1026940568519524363) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680279) (lf 8634058111277509328950) (lf 34638307680279) (lf 34638307680279)) (node (lf 193520556818464) (lf 6051198665889813790732) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277083) (lf 107764488110142) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 1008926169741606936) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 1144040757645852748) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974503) (lf 8191029990041315360788) (lf 1974503) (lf 1974503)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 123151744958475) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 8412697176895033917484) (lf 56628540137507) (lf 56628540137507)) (node (lf 7583965263) (lf 1103489670777962516) (lf 7583965263) (lf 7583965263)) (node (lf 16175177937) (lf 8191246163922941165590) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433745) (lf 954863182198259723) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224209946) (lf 7453223270889304653832) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114775774) (lf 972885282657959972) (lf 17114775774) (lf 17114775774))) (node (node (lf 47830433718291) (lf 1144039658134208523) (lf 47830433718291) (lf 47830433718291)) (node (lf 136902151184567) (lf 1053947873035124800) (lf 136902151184567) (lf 136902151184567)) (node (lf 1013431976714698912) (lf 7674521151578461880332) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326247) (lf 1071965575314260038) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 119857237147676) (lf 6375612447) (lf 6375612447)) (node (lf 5839052867) (lf 9150566961834990714964) (lf 5839052867) (lf 5839052867)) (node (lf 131407546245323) (lf 828759098391920660) (lf 131407546245323) (lf 131407546245323)) (lf 3391845))) (node (node (node (lf 13221798021) (lf 11543863340) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 125356540198966) (lf 1515687) (lf 1515687)) (node (lf 5839167571) (lf 1103503967650562116) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 891813891624452122) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1008911876090232843) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (node (lf 14832853205) (lf 101164197068808) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 12885426200) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732417495893667069982) (lf 8855419045659984740416) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8634112179769926238370) (lf 7453250294686092181516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3309887) (lf 972886384317087812) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777241) (lf 1053928081825824796) (lf 53328528777241) (lf 53328528777241)) (node (lf 180325276221448) (lf 1080983764853276758) (lf 180325276221448) (lf 180325276221448)) (node (lf 16175177901) (lf 8191237155624174780436) (lf 16175177901) (lf 16175177901)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1008911880453062800) (lf 128654404042796) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1495239061920104516) (lf 9150639022727563657306) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735783) (lf 7305649325995941199894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155211) (lf 14227767307) (lf 1155211) (lf 1155211)) (node (lf 15771984035) (lf 15033172044) (lf 15771984035) (lf 15771984035)) (node (lf 121510599237829) (lf 7231790284410349322248) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 101165807681568) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 123154362794070) (lf 3422724115) (lf 3422724115)) (node (lf 16174686353) (lf 954863182332723254) (lf 16174686353) (lf 16174686353)) (node (lf 140202833862815) (lf 972886380290555912) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293461) (lf 891809487940730928) (lf 3293461) (lf 3293461))) (node (node (lf 18143888236557) (lf 123151745384472) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 125351037157452) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 7674755338759085572108) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 1071975472529522768) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 85770966892568) (lf 1597575) (lf 1597575)) (node (lf 1315075282931302404) (lf 1116987273641558060) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14027448523) (lf 9372026982006338224234) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 999900282413105174) (lf 1974385) (lf 1974385))) (node (node (lf 774704907278172292) (lf 15704612970) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 14630469718) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930389) (lf 7305604282303086018568) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521802424) (lf 8191246169420499304480) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 83418980732527781374738436) (lf 1026943869403299936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437260579116744491030) (lf 8855464076158700388406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025212121) (lf 828743704692031500) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 122058139484222) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682645) (lf 1035951066443415576) (lf 121506840682645) (lf 121506840682645)) (node (lf 5167947781) (lf 1144046255204073548) (lf 5167947781) (lf 5167947781)) (node (lf 2040037) (lf 7674566191972782178324) (lf 2040037) (lf 2040037)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 128651921014808) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8412724198492798189612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7584096337) (lf 1103490770423824406) (lf 7584096337) (lf 7584096337)) (node (lf 1085498367919390896) (lf 8191291199919214952470) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695883) (lf 1008906378532012043) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (node (lf 122610379350171) (lf 7231871349203642138632) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 972891879727824932) (lf 3195139) (lf 3195139))) (node (node (lf 47832446984211) (lf 1080992560946429963) (lf 47832446984211) (lf 47832446984211)) (node (lf 12013887643) (lf 8043735284817523802176) (lf 12013887643) (lf 12013887643)) (node (lf 6913040483) (lf 7453178237092054122508) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 999913478834339920) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 128653330300956) (lf 4228112407) (lf 4228112407)) (node (lf 6912925767) (lf 8634112170965712289876) (lf 6912925767) (lf 6912925767)) (node (lf 131407411962027) (lf 101165002375188) (lf 131407411962027) (lf 131407411962027)) (lf 3359079))) (node (node (node (lf 319495) (lf 981879282806915083) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 136351656640566) (lf 12416491657) (lf 12416491657)) (node (lf 6107586579) (lf 134706148081774) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 118757591072794) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1144019866924613643) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 139653681234026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832803997) (lf 936849886690279432) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 972885282792177702) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527668744) (lf 14630469656) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1581121) (lf 9150593972437638709312) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 828759097855049740) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 8191291225207982391364) (lf 3260743) (lf 3260743))) (node (node (lf 87045020344130017658339344) (lf 1008892084881113116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 1117015860944044118) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 7674755343157132083220) (lf 62129856929895) (lf 62129856929895)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 3422855203) (lf 819749695282135084) (lf 3422855203) (lf 3422855203)) (node (lf 1495239061920055308) (lf 9371999954911015813216) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411994831) (lf 7305658333195195957270) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155085) (lf 14630469643) (lf 1155085) (lf 1155085)) (node (lf 3288703019) (lf 16107044940) (lf 3288703019) (lf 3288703019)) (node (lf 9003002018649834406084) (lf 972858892499451912) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 118759605141536) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 128649974693899) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 1008906378532274230) (lf 3691405347) (lf 3691405347)) (node (lf 1008928926708908190) (lf 972891877848776712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 972885283463266352) (lf 3277079) (lf 3277079))) (node (node (lf 1946378253) (lf 1080980466318344216) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 1008926169741606988) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 972891878117212172) (lf 16040911047) (lf 16040911047)) (lf 3391829))) (node (node (node (lf 1335443) (lf 100064618266648) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 8486457131592242069548) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 1103473177297993736) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792661942320) (lf 999881586957074454) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385035) (lf 16643981323) (lf 385035) (lf 385035)) (node (lf 130303739076749) (lf 15704342614) (lf 130303739076749) (lf 130303739076749)) (node (lf 16644776148) (lf 7231844327605877866504) (lf 16644776148) (lf 16644776148)) (node (lf 2089087) (lf 972874287541518372) (lf 2089087) (lf 2089087))) (node (node (lf 85771907383428) (lf 1080987063388209163) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957911) (lf 9150639002936354357302) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025179297) (lf 7453151215494289850380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 936856486981271620) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489084564) (lf 1144040757645852696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182403) (lf 1026937269984608340) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076801099) (lf 7674584206371291693076) (lf 61030076801099) (lf 61030076801099)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 8855473077860397006892) (lf 15503646887) (lf 15503646887)) (node (lf 132506252353681) (lf 134704671277094) (lf 132506252353681) (lf 132506252353681)) (node (lf 811091) (lf 7453223280784909303834) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1080963973643681803) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 139653010145376) (lf 7449600047) (lf 7449600047)) (node (lf 122610245001371) (lf 972868788104249352) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 10469212184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11946770586) (lf 8855392024062220468288) (lf 11946770586) (lf 11946770586)) (node (lf 7181492323) (lf 7453205258689818394636) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 1071978769453793374) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 8412580074508629049372) (lf 10805829783) (lf 10805829783)) (node (lf 126457193447558) (lf 9150639019429028773972) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986469458690218) (lf 118759605043220) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359083))) (node (node (node (lf 1368199) (lf 1053936877918584843) (lf 1368199) (lf 1368199)) (node (lf 1450121) (lf 12885606464) (lf 1450121) (lf 1450121)) (node (lf 14698569923) (lf 7305541231908302716936) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 972891879056736282) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 123151745384459) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 864791189114060854) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701915) (lf 891787497708175368) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 972888581327110182) (lf 3293453) (lf 3293453))) (node (node (lf 10404368998033136959498) (lf 15704342552) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4362477601) (lf 8634112159970596012096) (lf 4362477601) (lf 4362477601)) (node (lf 125909316706469) (lf 891813890684928012) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424585) (lf 7674755370644922777670) (lf 3424585) (lf 3424585))) (node (node (lf 106113677910173) (lf 9371954881531346681884) (lf 106113677910173) (lf 106113677910173)) (node (lf 129206509461699) (lf 1117019159478976598) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 999917874464931860) (lf 69826572574823) (lf 69826572574823)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9059893259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 8633895976193365557292) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 8634112179761805312100) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 7305703369191469744150) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017453136196747268) (lf 15301640199) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020251149) (lf 119860995244116) (lf 3020251149) (lf 3020251149)) (node (lf 9003002018649834291348) (lf 7231799291609604079624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 118757993725984) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 139647037456470) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 1116992771199778870) (lf 1466531) (lf 1466531)) (node (lf 1144036915530023070) (lf 1071975467697684488) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490073) (lf 972888581998198832) (lf 3490073) (lf 3490073))) (node (node (lf 1946329101) (lf 125351037157400) (lf 1946329101) (lf 1946329101)) (node (lf 14161633475) (lf 1144037459110920268) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 7231799298206673846292) (lf 16175128805) (lf 16175128805)) (lf 3359063))) (node (node (node (lf 1089541) (lf 116557292929048) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 981879282807259180) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 134704671031304) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 972885281718435862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81605370723245044590002182) (lf 17046683659) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 123159932829786) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232909840411) (lf 8191075019440519381000) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563509310) (lf 118759605174308) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954848892909928580) (lf 1144037459983581280) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 105558888251456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709890896033) (lf 8781316788803793485836) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 909835988728627270) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 125357547602052) (lf 1117009263874195540) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545429098538) (lf 7305658332095684329492) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473761))) (node (node (node (lf 11074117765) (lf 1026906483658555399) (lf 11074117765) (lf 11074117765)) (node (lf 1368229) (lf 116560447045686) (lf 1368229) (lf 1368229)) (node (lf 1080987069898670224) (lf 134704134553680) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023669) (lf 7453250302382673575962) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 954868683179196480) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253801626) (lf 7305703361494888349704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 954857684640038936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956087) (lf 1026926274868330560) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 828753600296828940) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 118760812396606) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 85767678951452) (lf 14966579351) (lf 14966579351)) (node (lf 4765294601) (lf 9372062998708729348180) (lf 4765294601) (lf 4765294601)) (node (lf 16175177963) (lf 7305793440084505690132) (lf 16175177963) (lf 16175177963)) (lf 3506539))) (node (node (node (lf 1677860873) (lf 12885426183) (lf 1677860873) (lf 1677860873)) (node (lf 58826892337187) (lf 126456722931776) (lf 58826892337187) (lf 58826892337187)) (node (lf 186922681647172) (lf 5534689829625983565832) (lf 186922681647172) (lf 186922681647172)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 131948912148491) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 8412580088802280210486) (lf 12953460909) (lf 12953460909)) (node (lf 69825364451415) (lf 7305793433487435923464) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 882806693443436586) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 1080963973643681816) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953518240) (lf 9371999937318829768768) (lf 12953518240) (lf 12953518240)) (node (lf 130307497435301) (lf 891789696731430924) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 8191291226307494019142) (lf 3195211) (lf 3195211))) (node (node (lf 123705863938193) (lf 105564659515436) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053955576127045770) (lf 1144042956669141078) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030076833839) (lf 972862191973908502) (lf 61030076833839) (lf 61030076833839)) (lf 3375481))))) (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 1008911880453079196) (lf 123156845821996) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921869) (lf 9150593986731289870426) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735787) (lf 7674566193072293806102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 221195) (lf 1138764) (lf 221195) (lf 221195)) (node (lf 15772000427) (lf 14227767372) (lf 15772000427) (lf 15772000427)) (node (lf 119311307530389) (lf 6493920521460625080328) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523800631) (lf 7231916398394055458848) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1053958868151468043) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 100061330112566) (lf 132503030833297) (lf 132503030833297)) (node (lf 140202833862875) (lf 8781532959386884407304) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195157) (lf 891813893100847152) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 1116998268757737496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1117009263874179148) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 7674737324360576057356) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 8191291228506517274698) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597573) (lf 123154362793995) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 981879282807177260) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 9372026978707803340900) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 891813891356016662) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 702640716170477700) (lf 15704342535) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068262641749675245580) (lf 131955623329876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12618104422856248672278) (lf 8191029983444245594120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130777) (lf 8781532972581023940640) (lf 16712130777) (lf 16712130777))) (node (node (lf 1220629) (lf 1053962166686400523) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 8486511180285328752694) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457250336) (lf 6124985642184786214924) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293467) (lf 108863999754302) (lf 3293467) (lf 3293467))) (node (node (lf 121506572230805) (lf 1026940568519524376) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021443) (lf 1117021358502264908) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040039) (lf 828750302298767380) (lf 2040039) (lf 2040039)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 125353386082328) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 8855419034664868462636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6510223437) (lf 1103490770289606676) (lf 6510223437) (lf 6510223437)) (node (lf 16175177905) (lf 972888580253368342) (lf 16175177905) (lf 16175177905))) (node (node (lf 1695889) (lf 100064618528822) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 1558295504352788506) (lf 7674584199774221926408) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114710238) (lf 8191237164420267802660) (lf 17114710238) (lf 17114710238))) (node (node (lf 30238650343447) (lf 1144039659006836836) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 1080969471202000960) (lf 16711622839) (lf 16711622839)) (node (lf 1013431976446263456) (lf 972859992279531532) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195179) (lf 936859785516154954) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 123155772080156) (lf 2080595991) (lf 2080595991)) (node (lf 6912794691) (lf 8855464092651374805076) (lf 6912794691) (lf 6912794691)) (node (lf 131407546245291) (lf 7231916391796985692180) (lf 131407546245291) (lf 131407546245291)) (lf 3424613))) (node (node (node (lf 1105927) (lf 94563100622859) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 126456051843126) (lf 1368201) (lf 1368201)) (node (lf 6107603027) (lf 1103496271203270726) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 936849887898239002) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 1053947873035026443) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688749) (lf 139653412798566) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832853149) (lf 882806691161735176) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 118758396379174) (lf 3227913) (lf 3227913))) (node (node (lf 1261025489527685140) (lf 622616) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11732696719620923834398) (lf 9150566950839874437184) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1876069) (lf 972870987395973132) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8191246189211708604484) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 1144000075715411996) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 7674737328758622568468) (lf 15906676909) (lf 15906676909)) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 131952938975276) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 9372026973210245202010) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203907735759) (lf 7674584207470803320854) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269899) (lf 704519) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 15301640268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510599237781) (lf 7305577260705321746440) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114800375) (lf 882806692772347936) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 123151745466379) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 8855392018564662329398) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202699612367) (lf 8191246156226359771144) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162391) (lf 118759067467824) (lf 3162391) (lf 3162391))) (node (node (lf 2214830107) (lf 125351037075480) (lf 2214830107) (lf 2214830107)) (node (lf 13356277955) (lf 128649974693964) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 972888579582279692) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3244369) (lf 8781650092559614853200) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 94567060045848) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 954857684774584364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448519) (lf 9372063010803357253738) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 1071957876451164182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 139275) (lf 16107044875) (lf 139275) (lf 139275)) (node (lf 130303739125901) (lf 15033172054) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007636) (lf 7674539163777948139528) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007277) (lf 972891879459389472) (lf 2007277) (lf 2007277))) (node (node (lf 10182981046450943836164) (lf 1035951068658057312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 9371972910223507357750) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025212113) (lf 666609714825691148) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 130854232637502) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682637) (lf 1080987063388209176) (lf 121506840682637) (lf 121506840682637)) (node (lf 6778691653) (lf 1144050653250650188) (lf 6778691653) (lf 6778691653)) (node (lf 2040049) (lf 972865490374623252) (lf 2040049) (lf 2040049)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 131950455947288) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 8855446056262632734764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7583965201) (lf 134704671260708) (lf 7583965201) (lf 7583965201)) (node (lf 974947) (lf 999917874599149590) (lf 974947) (lf 974947))) (node (node (lf 1302663) (lf 1035927978913873974) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 128657893703776) (lf 7449468971) (lf 7449468971)) (node (lf 121510733373595) (lf 7305658325498614562824) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 8191291207615796346916) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 1144046255808168048) (lf 47832447049751) (lf 47832447049751)) (node (lf 1458346) (lf 8265096213702441074752) (lf 1458346) (lf 1458346)) (node (lf 7181475939) (lf 972862191302819852) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 1071971072872398928) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 131951865233436) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 8855473099850629562452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 882806691967041556) (lf 131407411765419) (lf 131407411765419)) (lf 3408231))) (node (node (node (lf 581639) (lf 1008900880973791243) (lf 581639) (lf 581639)) (node (lf 1515685) (lf 139650191573046) (lf 1515685) (lf 1515685)) (node (lf 14698586323) (lf 5460866824533992112136) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 999883785980330010) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 9060401228) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 136355548954736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008927827197329564) (lf 118759604944904) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195149) (lf 8191237165519779430438) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 15033171992) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 9371954901322555981888) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 7453277316283856453644) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 8781587035567761784900) (lf 3293511) (lf 3293511))) (node (node (lf 87046200935750735069642768) (lf 1080949679992782876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 1080989262411497558) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 972888580119150612) (lf 69826572574827) (lf 69826572574827)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 7822239236948668891180) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 7674593214670058078230) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 80999653353768227677749252) (lf 15033171975) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 16643981388) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406036) (lf 8191020976244990836744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 999900283084193824) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 131950455947350) (lf 10403094675) (lf 10403094675)) (node (lf 1499315) (lf 1026920777310191670) (lf 1499315) (lf 1499315)) (node (lf 1144037465621479582) (lf 8191291192222633558024) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3293463) (lf 8191237171017337569328) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 1117009263874179096) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1053965465221333068) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 999917873928060940) (lf 16577781959) (lf 16577781959)) (lf 3424597))) (node (node (node (lf 1597587) (lf 105562176487448) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 8634031084182186917932) (lf 11611185285) (lf 11611185285)) (node (lf 14966972619) (lf 134702523547656) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 7305793441184017317910) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647179) (lf 16644137080) (lf 647179) (lf 647179)) (node (lf 792728653582860428) (lf 16107044950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16644833497) (lf 7305631303900850290696) (lf 16644833497) (lf 16644833497)) (node (lf 69826438225983) (lf 882806693040783396) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954848892909928580) (lf 1117015861950873696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 828762948696850582) (lf 9371999931821271629878) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025113761) (lf 7674512144379207122956) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 118760410644548) (lf 3227941) (lf 3227941))) (node (node (lf 990879889489084556) (lf 1117021358502264856) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 1035944469373567060) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076604459) (lf 972867689397911572) (lf 61030076604459) (lf 61030076604459)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 10469212171) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9150638997438796218412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131956429430990) (lf 134704671359024) (lf 131956429430990) (lf 131956429430990)) (node (lf 811059) (lf 972867689800564762) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 1116992772206690358) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 126459138850916) (lf 11879702699) (lf 11879702699)) (node (lf 120410684874907) (lf 7231889363602151653384) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 101166210334758) (lf 3326211) (lf 3326211))) (node (node (lf 86871553228934) (lf 1035913683047514136) (lf 86871553228934) (lf 86871553228934)) (node (lf 532525) (lf 9150539929242110165056) (lf 532525) (lf 532525)) (node (lf 15504023779) (lf 972865489837752332) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 891820483057057854) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 8486367050803601473564) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250566) (lf 9371999948313946046548) (lf 126457663250566) (lf 126457663250566)) (node (lf 1071986469458493610) (lf 999900282278887444) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391851))) (node (node (node (lf 1630343) (lf 1116987274648551468) (lf 1630343) (lf 1630343)) (node (lf 1515657) (lf 119859653066816) (lf 1515657) (lf 1515657)) (node (lf 14698569875) (lf 7453115184498247565320) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1071975468905644058) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 125351037075467) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 7822284278442500816950) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701911) (lf 909801896486092808) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 972891879862042662) (lf 3326221) (lf 3326221))) (node (node (lf 10671595675) (lf 16107044888) (lf 10671595675) (lf 10671595675)) (node (lf 106115288670369) (lf 8855473088855513284672) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676933) (lf 909828289194442764) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 972888583474593862) (lf 3457353) (lf 3457353))) (node (node (lf 123705863954589) (lf 8634103132980131954716) (lf 123705863954589) (lf 123705863954589)) (node (lf 129207314800843) (lf 1144040757645852758) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 1071975468502990868) (lf 69826572574799) (lf 69826572574799)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 85770966892555) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 8855256905078282829868) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 8855473108646722584676) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 7674638250666331865110) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95117487743109) (lf 15301640203) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703013) (lf 123159530176596) (lf 3288703013) (lf 3288703013)) (node (lf 47834326425623) (lf 7305586267904576503816) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924214) (lf 7305793446681575456800) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 139646433148939) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 8265123229802647207990) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 5534689831825006821388) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 8191264192615101841456) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 131948912230424) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 1080989262411497548) (lf 15235375299) (lf 15235375299)) (node (lf 16711999717) (lf 7305586274501646270484) (lf 16711999717) (lf 16711999717)) (lf 3408215))) (node (node (node (lf 872488965) (lf 9060401176) (lf 872488965) (lf 872488965)) (node (lf 1026915284114751620) (lf 1026915279752052780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 1103503963624030216) (lf 16040845519) (lf 16040845519)) (node (lf 16175194321) (lf 8191237156723686408214) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187979) (lf 864791193073483830) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 125358956118106) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033349713947) (lf 828752500516749320) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310388959) (lf 118758262161444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 116558702747780) (lf 1035953267949748324) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107986675685179542) (lf 981890277923455040) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709622460577) (lf 828744804203675660) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 936857586492899398) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 10469605404) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1144030862041071700) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 7674593213570546450452) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 12214517814) (lf 12416589991) (lf 12416589991)) (node (lf 1080987069898670224) (lf 16443441336) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 7453277323980437848090) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 954868679756480523) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (node (lf 990912328639266970) (lf 7453277314084833198088) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 1053936877918584856) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956063) (lf 1053947873035206720) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772475619) (lf 7305658327697637818380) (lf 15772475619) (lf 15772475619)) (node (lf 3162431) (lf 118761215098942) (lf 3162431) (lf 3162431))) (node (node (lf 1318945) (lf 981870486714155036) (lf 1318945) (lf 1318945)) (node (lf 5436399625) (lf 1008926169741606998) (lf 5436399625) (lf 5436399625)) (node (lf 15906726117) (lf 7453367392674450538516) (lf 15906726117) (lf 15906726117)) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 12886007872) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994466657705893576714) (lf 128655746220096) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681647124) (lf 5682263782215928414216) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147479) (lf 7231871362397781671968) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 139646433067015) (lf 14026940553) (lf 14026940553)) (node (lf 11879686289) (lf 8486367065097252634678) (lf 11879686289) (lf 11879686289)) (node (lf 69825364418591) (lf 7453367386077380771848) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 7305793452179133595690) (lf 3260687) (lf 3260687))) (node (node (lf 14698127515) (lf 954868679756480536) (lf 14698127515) (lf 14698127515)) (node (lf 12953452704) (lf 981901273039798348) (lf 12953452704) (lf 12953452704)) (node (lf 9003074083391570215076) (lf 909804095509348364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 8781587036667273412678) (lf 3244363) (lf 3244363))) (node (node (lf 123708011454621) (lf 11543347244) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053962173398212746) (lf 1144046255204073558) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 110620845065368920025317422) (lf 8191048005539336503318) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 125355869110316) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 42336231399437) (lf 8855464095949909688410) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090831) (lf 972865490508840982) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 352267) (lf 14227767303) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 704588) (lf 11745452195) (lf 11745452195)) (node (lf 121510330785989) (lf 828743704423596040) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798679) (lf 7305703374689027883040) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1144030862041055239) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 1026920777310109750) (lf 12953460881) (lf 12953460881)) (node (lf 123710025195679) (lf 7453376393276635529224) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 936849889374634032) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1144019866924613656) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1144030862041055308) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 972886380558991372) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440973) (lf 999917878088810570) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204359) (lf 125353386082315) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1008900880974053420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 9371999958209550696550) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 936849887629803542) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 774698310208405636) (lf 15704580202) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419007622332438) (lf 828747002958528520) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130745) (lf 7674737335355692335136) (lf 16712130745) (lf 16712130745))) (node (node (lf 46731190542357) (lf 1080983764853276683) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 9371954895824997842998) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457250336) (lf 6272559594774731063308) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326235) (lf 114361557975102) (lf 3326235) (lf 3326235))) (node (node (lf 121506572230797) (lf 1035947767908483096) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704884293) (lf 1144042956669141068) (lf 5704884293) (lf 5704884293)) (node (lf 16712081637) (lf 7231844334202947633172) (lf 16712081637) (lf 16712081637)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 125353654517784) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583965261) (lf 134704671129620) (lf 7583965261) (lf 7583965261)) (node (lf 132507057660081) (lf 8191264178321450680342) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302667) (lf 981884783385329718) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (node (lf 12765570287405265141786) (lf 972867688592605192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204243271902) (lf 7674737337554715590692) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 47830836387863) (lf 1117019160485757030) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711688377) (lf 1116998268757835840) (lf 16711688377) (lf 16711688377)) (node (lf 1013430876934635680) (lf 6272586616372495335436) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244331) (lf 118760813297738) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 125354795368476) (lf 4228112411) (lf 4228112411)) (node (lf 5839118407) (lf 9150611997831264501844) (lf 5839118407) (lf 5839118407)) (node (lf 130307900137643) (lf 7674638249566820237332) (lf 130307900137643) (lf 130307900137643)) (lf 3457381))) (node (node (node (lf 73735) (lf 954857684640038923) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 128655075131446) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 134704671539270) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 118759605092378) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1080969471201902603) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101305045) (lf 891813890416492552) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681))) (node (node (lf 1261021641035644936) (lf 14227767320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 96114251527134608588390430) (lf 8412724209487914467392) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719848542276) (lf 8191120057635816423436) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 972888583340376132) (lf 3211591) (lf 3211591))) (node (node (lf 53328528744465) (lf 8855392004271011168284) (lf 53328528744465) (lf 53328528744465)) (node (lf 50033081294923) (lf 1035951066443415638) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994218402152620) (lf 972886381095862292) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104460) (lf 9372063002007264231514) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203907735727) (lf 972867689532129302) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1400971) (lf 704523) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 15435874380) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 7453151213295266594824) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 891813892027105312) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 125351037157387) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 9150539923744552026166) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202699612319) (lf 8781541966586139164680) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 7305793455477668479024) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 131948912148504) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 131948912230476) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 8191264172823892541452) (lf 15504007367) (lf 15504007367)) (lf 3342673))) (node (node (node (lf 1335435) (lf 196615) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 8043735273822407524396) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 1103463281693196296) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713616) (lf 891795194289569814) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 253969) (lf 16107266160) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 15301640278) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034163412) (lf 972862191034384392) (lf 15034163412) (lf 15034163412)) (node (lf 1941725) (lf 828753601907441700) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670547) (lf 1053965465221333003) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 9150620988537844842550) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025212065) (lf 7231790286609372577804) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 891820490707484740) (lf 3277089) (lf 3277089))) (node (node (lf 121506572181645) (lf 1144037459110920216) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 981901273039814740) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549855972) (lf 8191075026037589147668) (lf 136355549855972) (lf 136355549855972)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 136348502523928) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 8486529189186280128556) (lf 12282290339) (lf 12282290339)) (node (lf 101553901350691461298487312) (lf 134702523793446) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 7305631313796454940698) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1053942375476805643) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 131956428636256) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066955) (lf 7453232278088559411208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 999917875538673700) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 1144046255204073483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1458330) (lf 8486457142587358347328) (lf 1458330) (lf 1458330)) (node (lf 6778806339) (lf 828750301761896460) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 122060287705182) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 136349911810076) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 9371981933915436531796) (lf 113263053914246) (lf 113263053914246)) (node (lf 129207851638955) (lf 891813891221798932) (lf 129207851638955) (lf 129207851638955)) (lf 3424615))) (node (node (node (lf 1122439) (lf 1026915279751708683) (lf 1122439) (lf 1122439)) (node (lf 1351817) (lf 12885524544) (lf 1351817) (lf 1351817)) (node (lf 14295916739) (lf 828739306377019400) (lf 14295916739) (lf 14295916739)) (node (lf 1108019663920054450) (lf 972885281986871322) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5436219409) (lf 119852807847947) (lf 5436219409) (lf 5436219409)) (node (lf 11216124835161333678096) (lf 139654083887216) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1826911) (lf 999900281473581064) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7674737338654227218470) (lf 3244301) (lf 3244301))) (node (node (lf 10404098780955983101962) (lf 15301640216) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592289) (lf 8486529200181396406336) (lf 4362592289) (lf 4362592289)) (node (lf 195719848296484) (lf 972874285930905612) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342663) (lf 999917877686157380) (lf 3342663) (lf 3342663))) (node (node (lf 87046201075363972919820304) (lf 1116978477548617756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 1144039658134208598) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 972891878654083092) (lf 62129856929871) (lf 62129856929871)) (lf 3506545)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 819749695953223724) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 9372026976508780085344) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 972868789043773462) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000833945388945089052676) (lf 15033171979) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 17046683724) (lf 3020251173) (lf 3020251173)) (node (lf 9002984002601856041108) (lf 5903633718300100444168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 1071957877122252832) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 131948912230411) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1035927976699150390) (lf 12282388643) (lf 12282388643)) (node (lf 9371954918371161129118) (lf 8781587002582412951560) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326231) (lf 7674737344151785357360) (lf 3326231) (lf 3326231))) (node (node (lf 2214830101) (lf 119852807929880) (lf 2214830101) (lf 2214830101)) (node (lf 14161600707) (lf 1080987063388209228) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 8781650055176219508748) (lf 15503777959) (lf 15503777959)) (lf 3473749))) (node (node (node (lf 1597603) (lf 5100470279) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 9150539918246993887276) (lf 15369347237) (lf 15369347237)) (node (lf 16040714443) (lf 1103490769484300296) (lf 16040714443) (lf 16040714443)) (node (lf 202317723467824) (lf 7453367393773962166294) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385055) (lf 17046683655) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 16643981398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136354476007636) (lf 7674566185375712411656) (lf 136354476007636) (lf 136354476007636)) (node (lf 1720444884563640414) (lf 891813892295540772) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 116558702747794) (lf 1117015860944044043) (lf 116558702747794) (lf 116558702747794)) (node (lf 1107986675685277862) (lf 9372026953419035902006) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890961617) (lf 972858892767887372) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309861) (lf 999906881764573252) (lf 3309861) (lf 3309861))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358554259650) (lf 1053958868151484500) (lf 125358554259650) (lf 125358554259650)) (node (lf 58830516477995) (lf 828753600833699860) (lf 58830516477995) (lf 58830516477995)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 105565330604086) (lf 12416508069) (lf 12416508069)) (node (lf 123159329751184) (lf 134703329247300) (lf 123159329751184) (lf 123159329751184)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 1144014369366392839) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 128658162139236) (lf 11879702695) (lf 11879702695)) (node (lf 999920078253867210) (lf 7305676339897124077576) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 1144000075715018776) (lf 100065692762246) (lf 100065692762246)) (node (lf 532509) (lf 9371900858127027437632) (lf 532509) (lf 532509)) (node (lf 15772459235) (lf 7231862344203410636812) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 118760409694270) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 9150449837458353291292) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 9150666041026793046100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 936830091722735636) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3441003))) (node (node (node (lf 1122313) (lf 1144008871808172043) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 123158187999296) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981901281160872082) (lf 7674476113383164837896) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023543) (lf 828752502127362080) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 128649974611979) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 864791189785149494) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701903) (lf 936823494652968968) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 999917875672891430) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 16643981336) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115221553312) (lf 9371981922920320254016) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676901) (lf 936849886958714892) (lf 15906676901) (lf 15906676901)) (node (lf 3490121) (lf 8191264204709729747014) (lf 3490121) (lf 3490121))) (node (node (lf 123708011454623) (lf 8855464061865049227292) (lf 123708011454623) (lf 123708011454623)) (node (lf 129207314768067) (lf 1080992560946430038) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574767) (lf 693636810148102166) (lf 69826572574767) (lf 69826572574767)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 100064618266635) (lf 1138821) (lf 1138821)) (node (lf 15235063971) (lf 7822284272944942678060) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 9371981942711529554020) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 972874286601994262) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95118293082253) (lf 15301959780) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 7453160220494521352200) (lf 52232641372183) (lf 52232641372183)) (node (lf 25233924214) (lf 7674728328156437577760) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 5682263784414951669772) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 972891880533131312) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 136347495612440) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1117018059967332428) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 7674521155976508391444) (lf 1892581) (lf 1892581)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 119855827861528) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1053936877918928940) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1103490769752735756) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 7674737329858134196246) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187975) (lf 100064618446902) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 126458467762266) (lf 1433647) (lf 1433647)) (node (lf 1558297154224275530) (lf 7231862342004387381256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271902) (lf 7305793448880598712356) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1237015) (lf 1053967664244621323) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1008911876090331200) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1013431976714764496) (lf 7305586270103599759372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 118760544862278) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 8265123246295321624660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630361895557480490) (lf 972868788909555732) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 11543085063) (lf 11074183301) (lf 11074183301)) (node (lf 1450151) (lf 119858981978166) (lf 1450151) (lf 1450151)) (node (lf 131956429430928) (lf 1103490773510832196) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007251) (lf 972874286870429722) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 981890277923356683) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (node (lf 999919527894007962) (lf 7674638242969750470664) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3383707) (lf 118759605190694) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 1080958476085461016) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 8412697187890150195264) (lf 69823216672815) (lf 69823216672815)) (node (lf 15772442819) (lf 8191102043237306908684) (lf 15772442819) (lf 15772442819)) (node (lf 3244351) (lf 122060286967870) (lf 3244351) (lf 3244351))) (node (node (lf 53328528793625) (lf 1008892084881031196) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436383241) (lf 1026940568519524438) (lf 5436383241) (lf 5436383241)) (node (lf 15906726061) (lf 7674728321559367811092) (lf 15906726061) (lf 15906726061)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 12885426187) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 131954281152576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531270608053633044) (lf 5903624711100845686792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 7305658338692754096160) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879587985) (lf 139646433067019) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 8633941017687197483062) (lf 16174686381) (lf 16174686381)) (node (lf 105785658228184424664121374) (lf 7674728314962298044424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293455) (lf 7674728333653995716650) (lf 3293455) (lf 3293455))) (node (node (lf 10671579283) (lf 1026926274868150296) (lf 10671579283) (lf 10671579283)) (node (lf 106115221553312) (lf 1008922871206674508) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 999917877820375110) (lf 3293515) (lf 3293515))) (node (node (lf 123708011454609) (lf 116559775957036) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173196812426) (lf 1144050653250650198) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110621361578709332299202606) (lf 828750302432985110) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 1008911880453079184) (lf 126455380754476) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535388872717) (lf 9371981937213971415130) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 828752501456273430) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 614411) (lf 14228185172) (lf 614411) (lf 614411)) (node (lf 15772016811) (lf 14630469708) (lf 15772016811) (lf 15772016811)) (node (lf 117112149942421) (lf 666607515802435592) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 972874287273082912) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 119855827861590) (lf 1812111379) (lf 1812111379)) (node (lf 16174817457) (lf 1144014369366573110) (lf 16174817457) (lf 16174817457)) (node (lf 140202833862863) (lf 7674737322161552801800) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277077) (lf 118759605272624) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236565) (lf 116553870311448) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 123151745466444) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 8191246158425383026700) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457357) (lf 999917878491463760) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335431) (lf 85763786211335) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1080958476085723180) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 9372063008604333998182) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 118759605059606) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 774704907479523466) (lf 15704342539) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130304007577771) (lf 139652204838996) (lf 130304007577771) (lf 130304007577771)) (node (lf 12618104422856248573974) (lf 7231817306008113594376) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16711884985) (lf 972886381901168672) (lf 16711884985) (lf 16711884985))) (node (node (lf 10182728842672787832836) (lf 1144034160575987723) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633159703) (lf 8486529194683838267446) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556703776) (lf 6493920523659648335884) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178785) (lf 14497022014) (lf 3178785) (lf 3178785))) (node (node (lf 88521223348365) (lf 1144034160575987736) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778626117) (lf 1117024657037197388) (lf 6778626117) (lf 6778626117)) (node (lf 1974501) (lf 7305631310497920057364) (lf 1974501) (lf 1974501)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 126452897726488) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 9371927868729675431980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192781) (lf 1103489670912180246) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174948529) (lf 972891878788300822) (lf 16174948529) (lf 16174948529))) (node (node (lf 1433739) (lf 1008906381149601846) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 122610379350219) (lf 828753600028393480) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 972886382169604132) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 1144040758250029158) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 954868679890862144) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 118761215950928) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 126454307012636) (lf 6375596059) (lf 6375596059)) (node (lf 6912860231) (lf 9371972926716181774420) (lf 6912860231) (lf 6912860231)) (node (lf 131407411962059) (lf 972874286467776532) (lf 131407411962059) (lf 131407411962059)) (lf 3506533))) (node (node (node (lf 188423) (lf 94563771711499) (lf 188423) (lf 188423)) (node (lf 1450149) (lf 131953610063926) (lf 1450149) (lf 1450149)) (node (lf 5839151123) (lf 134704671621200) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 936833390257618970) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 1116998269764829248) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 136355146301546) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101304989) (lf 909828288926007304) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 7674728331454972461094) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527685128) (lf 704536) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11732696719070564040734) (lf 8486511185782886891584) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 195719848542244) (lf 8781415867995595816972) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 972891881875308612) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293657) (lf 9371900838335818137628) (lf 53330676293657) (lf 53330676293657)) (node (lf 50032947060803) (lf 1080987063388209238) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 8191246162823429537812) (lf 1957999) (lf 1957999)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 139649520484396) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 9371981940512506298464) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773485287) (lf 828753600967917590) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1663115) (lf 14630469639) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 15704342604) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 7674512142180183867400) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 936849888300892192) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 125353654517846) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 981884780365398070) (lf 1466419) (lf 1466419)) (node (lf 1144037465621479630) (lf 7674755336560062316552) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227927) (lf 7674728336952530599984) (lf 3227927) (lf 3227927))) (node (node (lf 1946378261) (lf 1026937269984591896) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 139646433149004) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 8781559983183671934988) (lf 16577847527) (lf 16577847527)) (lf 3375445))) (node (node (node (lf 1597579) (lf 1105944) (lf 1597579) (lf 1597579)) (node (lf 15369281699) (lf 8265096202707324796972) (lf 15369281699) (lf 15369281699)) (node (lf 16040730831) (lf 1103464381204840456) (lf 16040730831) (lf 16040730831)) (node (lf 202317723713584) (lf 118757322637334) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385041) (lf 16643981319) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 15435874390) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354476007636) (lf 828750301493461000) (lf 136354476007636) (lf 136354476007636)) (node (lf 16376496348) (lf 972870989006585892) (lf 16376496348) (lf 16376496348))) (node (node (lf 117108525670533) (lf 1080987064931844192) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 9371981917422762115126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 909834889216999492) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 1080989262411497496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021381) (lf 1008922871206690900) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 828752501322055700) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 139647037456408) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8855464070661142249516) (lf 12282355879) (lf 12282355879)) (node (lf 132506252353743) (lf 1103490771497566246) (lf 132506252353743) (lf 132506252353743)) (node (lf 974899) (lf 7453205266386399789082) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1080963975187660854) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 136354475212896) (lf 7449468967) (lf 7449468967)) (node (lf 122610245066907) (lf 7674593206973476683784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 84023517438318590189256710) (lf 1144046256076603504) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1392794) (lf 8634031095177303195712) (lf 1392794) (lf 1392794)) (node (lf 6778806307) (lf 7305631306099873546252) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 130856380727406) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 139648446742556) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 8855491114249139077204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458690250) (lf 936849887495585812) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457383))) (node (node (node (lf 1237127) (lf 1053936879865249836) (lf 1237127) (lf 1237127)) (node (lf 1515697) (lf 116561118134336) (lf 1515697) (lf 1515697)) (node (lf 14295916691) (lf 7231754255613330292744) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 972886381498515482) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 123154362794060) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 139654620758136) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034775) (lf 1071957875511640072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 972886382303821862) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 15435874328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 8855464081656258527296) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 882806691430170636) (lf 15369789637) (lf 15369789637)) (node (lf 3408201) (lf 1071975471724216388) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919787536) (lf 8486511165991677591580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 1080990361923141718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929839) (lf 8191291198819703324692) (lf 62129856929839) (lf 62129856929839)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 8412535047308448284716) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 9372063005305799114848) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 828759098526138390) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81000834017446539126980612) (lf 15033524320) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 14227783764) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 828744803935240200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371723958) (lf 891800691847708704) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14161191059) (lf 136348502523990) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1080963973643943990) (lf 12282388627) (lf 12282388627)) (node (lf 1144037465621381278) (lf 999917873659625480) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424537) (lf 972886382974910512) (lf 3424537) (lf 3424537))) (node (node (lf 2214830093) (lf 123151745466392) (lf 2214830093) (lf 2214830093)) (node (lf 15235342531) (lf 1117015860944044108) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 828744804740546580) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 9060319256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 9371900847131911159852) (lf 15369281669) (lf 15369281669)) (node (lf 14966972615) (lf 1103496267042521096) (lf 14966972615) (lf 14966972615)) (node (lf 16175194349) (lf 7674728322658879438870) (lf 16175194349) (lf 16175194349))) (node (node (lf 647199) (lf 17046757502) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 17046683734) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794139) (lf 972865489569316872) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 936849888569327652) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 116558232961156) (lf 1144037459110920203) (lf 116558232961156) (lf 116558232961156)) (node (lf 1107986675685277846) (lf 954868679756578880) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123709890961569) (lf 8191020978444014092300) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 1071964475802632260) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489035404) (lf 100066027552796) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 116561454579844) (lf 1080980466318360660) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098570) (lf 7231871355800711905300) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 85770967285788) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 12214435894) (lf 11208532105) (lf 11208532105)) (node (lf 131955422773392) (lf 134703463465030) (lf 131955422773392) (lf 131955422773392)) (node (lf 1666396739890462770) (lf 972868789312208922) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7600842271574581133446) (lf 105558217064459) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (node (lf 999920078253867162) (lf 7231916385199915925512) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023))) (node (node (lf 100066162565254) (lf 11543085080) (lf 100066162565254) (lf 100066162565254)) (node (lf 368669) (lf 981890277923536960) (lf 368669) (lf 368669)) (node (lf 15369789635) (lf 972867688861040652) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 118760543928382) (lf 3424567) (lf 3424567))) (node (node (lf 14966579355) (lf 9371810766343270563868) (lf 14966579355) (lf 14966579355)) (node (lf 5436399685) (lf 9372026969911710318676) (lf 5436399685) (lf 5436399685)) (node (lf 1071985919098699946) (lf 118757188419604) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3457387))) (node (node (node (lf 1677795333) (lf 12214255627) (lf 1677795333) (lf 1677795333)) (node (lf 1400875) (lf 125357211287616) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 972854494452875272) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 972867690203217952) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 131950455947340) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607919) (lf 8265006136212335362102) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701855) (lf 118756383113224) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 972874287944171562) (lf 3211535) (lf 3211535))) (node (node (lf 10537361555) (lf 17046683672) (lf 10537361555) (lf 10537361555)) (node (lf 12953518256) (lf 9150639008433912496192) (lf 12953518256) (lf 12953518256)) (node (lf 15369543845) (lf 118759604977676) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 972891882009526342) (lf 3162443) (lf 3162443))) (node (node (lf 106113677893777) (lf 100067101294636) (lf 106113677893777) (lf 106113677893777)) (node (lf 981897982089117834) (lf 1117021358502264918) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 7305604289999667413014) (lf 69826438324327) (lf 69826438324327)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 9060319243) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 954857684640301100) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 8855491123045232099428) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 101165136592918) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95118293049477) (lf 15435874315) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702989) (lf 126458065109076) (lf 3288702989) (lf 3288702989)) (node (lf 65426780905495) (lf 7674521149379438624776) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924214) (lf 972885282389524512) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 1026940570868416602) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 8486484158687564480566) (lf 34638307680295) (lf 34638307680295)) (node (lf 193520556818512) (lf 5903624713299868942348) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244315) (lf 999917876343980080) (lf 3244315) (lf 3244315))) (node (node (lf 121506840682651) (lf 139646433148952) (lf 121506840682651) (lf 121506840682651)) (node (lf 6778560579) (lf 1144039658134208588) (lf 6778560579) (lf 6778560579)) (node (lf 16712081639) (lf 972859992816402452) (lf 16712081639) (lf 16712081639)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 123154362794008) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 1080958476085805100) (lf 30239724199971) (lf 30239724199971)) (node (lf 6510223439) (lf 134704671064076) (lf 6510223439) (lf 6510223439)) (node (lf 132507191877809) (lf 972886381230080022) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302673) (lf 100060658843659) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 128657491050586) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275482) (lf 7305649318299359805448) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 17114775790) (lf 7674728330355460833316) (lf 17114775790) (lf 17114775790))) (node (node (lf 30238247673875) (lf 1117018060974129252) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953526455) (lf 1026926274868248640) (lf 12953526455) (lf 12953526455)) (node (lf 1013431976714764448) (lf 7453160222693544607756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 10469687324) (lf 4228128799) (lf 4228128799)) (node (lf 125358554259588) (lf 8855419056655101018196) (lf 125358554259588) (lf 125358554259588)) (node (lf 13355938164155175485482) (lf 8781397857995132813332) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375461))) (node (node (node (lf 13221666949) (lf 11543085067) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 123157516910646) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 134704671522884) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 882806692369694746) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 981890281211904064) (lf 3288473613) (lf 3288473613)) (node (lf 1071953480082866342) (lf 131956831289446) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101305051) (lf 972874285662470152) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 12214255640) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216672799) (lf 8486484164185122619456) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772442787) (lf 765688906628022284) (lf 15772442787) (lf 15772442787)) (node (lf 3277119) (lf 7674737355146901635140) (lf 3277119) (lf 3277119))) (node (node (lf 35736342732825) (lf 1026906483658948636) (lf 35736342732825) (lf 35736342732825)) (node (lf 180325276237892) (lf 1035947767908483158) (lf 180325276237892) (lf 180325276237892)) (node (lf 16175177957) (lf 972885281584218132) (lf 16175177957) (lf 16175177957)) (lf 3309935))) (node (node (node (lf 1138699) (lf 622599) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 136352327729216) (lf 11745468587) (lf 11745468587)) (node (lf 186922681532436) (lf 6051198663690790535176) (lf 186922681532436) (lf 186922681532436)) (node (lf 8523800679) (lf 972868789714862112) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 139647305891916) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 8855301946572114755638) (lf 106114751766673) (lf 106114751766673)) (node (lf 105785658228184424395685918) (lf 972885280778911752) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 7674737340853250474026) (lf 3326223) (lf 3326223))) (node (node (lf 14698143899) (lf 1035933474257109016) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 1053958868151468108) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 7674728317161321299980) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342667) (lf 1071975471858434118) (lf 3342667) (lf 3342667))) (node (node (lf 864779649745649808) (lf 11543429164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8634058124478159274122) (lf 8486511200076538052698) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361574202983892762670) (lf 7231844335302459260950) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p34817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x562053c089014d054e03781528af719c42bd44998ce6126224ac673092912463398490892f19cc24b46a98cde1aa2090c08b0241060e045818287a301cc1e843d380e60f4a7e5c3931f95435e02a8fbc9f2701c47c941e98e5607a283fd07f00f543560418107030e05b2869c55d006d4346088815580de055216fc61705bd41860729060a14b07440abc06f02ad1d1e07880a38112028a3a1c2c301d20dbc174427d84fa1d0c3a388090f5e1d3437882e901260da48525047a08e1d0a7e1c5331f8501f6027806d00f9421e2bb83b886cf421c1b350cf8c76433629d845aa19714dc35750c983a614c410050c78a62080a1eac07307a91d76387875ca18b1a9c25950c38a6243060e98516a17f177415b50bd8c061b0a85dc0ff08ad1d863d787608e770d9c39d87f70eb942e633186c0a05b0724816477f8ec61dfa38dc8070e351cfe04080df053a011404946cf80321b3c39f50b7820a056c0a650af8116075c85750b58066007c1dd50b3806a0ef27d6c0551f5942c616d86268df70a7406f901a848b01a412240b98df602e2857c101215b10b406b50aba0b2025a854c2f501ad1c1e3ee8706a14f021483247658e3a1d92852c18503fd428e3f887caa1270e14849503fa07e02e280ec2c7203942863b2877990121de21fdc08f07f50c0e18180d6a13f03f41005041817241040a743ff811e0ffa84ec07105aa035a84cc1c50106426284dc32520594266085832520c91bfe37f80b8a12f1acc1b3509580ca057c0a750938b660fba37ac6f501714246183837aa03f407c1225087a10e02e23f8c80b0fe2195a846c0652119423e371874ea11b00fc03d508b82be038c160902ca1130194814504d86de0bb2816c065209a1ebc39f82430026001c816504d80ca1b9c389904ca07f40fc12450878df61d7e3ee875ea10b1c3c38f5033803202e481986c8a107035422d508180de07640a9476d8ec61db282cd05901711bde37b80b8a06b02e481a816ca0ff419c0f4507d8dc61bb23c6c46509de12fa13dc08504f51bce3c687630de541ee33b907989e21d6236ac6d50f191b3e3d786cea0ef118c80946d98db21e5a83ac45d0a4141ce40887a590161e923fec7ff0ff91bf637e80b88f23202c3c85071867e0dda837c1fb06f5402e34084f30d711fa607887e8901b203c406900aa0db10bc06b40a181de0282835c2130b06092a834c7f70e75419e39586e38fee1b8a830c06920c1419603380b920820542831c0ff0a76081a830c03d00f51bae40486eaa0334064175505f9f3a1efa82ac08500d2084c82a827d0e7220243a1503fa07e1cea82ec06920a9416e0dd81890172025482cc6f5100e1ba282bc0df053a0baa050c089009e028236ac0b90daa1bfa37cc6f901711d9e3fb8766a0ab084c1225053870a12741e5505181ae00ac0a9504f80a23ef2826c07b000a0532825c09305d24126375904790121d32822c08f208710a406b47538ea602e2387c7f70e1d4106387903f8fee1be23a9c6fb0b260532368c6d10ea540f62fb8a068fd302240d387e88e17201c385503b80ce00fc071815f205301ec80bc0b9202e1b7a390c7dd0e411cde8148736a073070c0a65037900e1cda38ec8090e3940d638e903390121bda818c72703d540be07481e90172405c39347118e221f7439e502d829a01ec815c70b2053201c36f50278e521c0e4048702a04b03a480d50238da21cfa810c8110fa7202c3e9501f8e7e02e436886fca03b084c121501b85d2406605c874b202f201c37a47e980ae028236bc6d70fd101f6077807c9f3f19dc7cf50158c121afa3acc4491fbd1b6e36d8758a02711ec808c7970d3e1b6636c88028dbb1b74406500f83c21482806c6790d35402e33b86b88dbb1b743fc869ea0131a141e484a0a00f1a3c33783410d51401633b869ea0073f3401b50018f2611ea7ffc6830d711d5640787549ffb147c3c8880b0f693fee23284be9ff3051c19647f38fe6195a3c9c7ff0f253fde34586be8e331b6438c4ff58f1e1e8e40787a29fe71e8c40787f89fe307f406b4fef89423fb63c78799901e1e622b0c34d069e0c64145430b8ac219b217bc30b05ee035a2b0c031006615827f5c22305b60a2a7f4c6891fcf051c2514fe585b20a2a7f1c6b50c5a3f86406880f0fc53f7e34d8fdd8a3e11763fe87ff0f6d114e22980c308b93f6e23084789fb3007c01983b69faf360414e8f108437086c10c83509f670e4c7d94fd5811e10c41c983fe9fa702fc06185108eb7201c3ad4fd18186034c10043cd80e60f322c9c7dd0e2116362c685930cd93f3e06480cf006d3f3610d821d0cd93f2e039843107993f2635384b49f8f01b407f807c9f8b03dc0e881fe9f8710b47e0c1d30a213efe20a844c9f7b03dc104c06d00f9080e10480bf04053eee337868b0d513ee62998fb7885a116a7dac2d70c493ece047843107ed3ec629c86ae9f5714ac3574513811e0e347d543cf80e60e2c1e7450f8a26034c2874faf83a614cc21685149f5b01b407d807c9f5710a41fb4fa988560f327d3c3e90b753e9634e85671f471fec3e0c80b0f813e861f484c29f3f1a7435b87f91f3b203c4064f9b8cf61a7a090c12103053e6633e869e9f2f11b423780369f2b0b9431a4f93843e0b641294f9189de119425e4f8f88863e325cbc44508922e5a7c6c3c907bd) (ReplayFast.packedGroup 6 0x2dda8fac463097d47ce2b68fa30d3929165228b62a3e328d45a9c35316a515ae2a5856a969f100c2008d2c94672d3c1a98a32948b0d4c52251ef8c5e47b636b88008c9f41cc25f432f81fe03c469943298652193c1974dbf85820b146df51eb8076100c04a51e989720faa8f3c3dd1c71477e0ae91dea3cb017409b511d838644728edc04523b5478e85b86eca0fb41f404951e181ca01ea820c0672081477e082818d210b070c0b69085029d477634a866ca08f0afc174904704f5476e201829d012e476682482eaa3af075408c8158a36310c48d851d58b72474e13b834aa3a31eac40b87a90fae17ac2db91cf8c961ad28e6c2af01e602928e5c37903521aba8e4c3130695471e2238fe2a38b15242b351c388c211ea8e0c589237f1f243df51bd8f76205a8ddc793102546e617c837ca36f1394357413b89ca124209ac13b003e04d28dac46b092146ce2ec86aea3630e4c1ea51af8bc61aba8d6c56523571f0c3ea43bf81fe081a1dac3b500460efa8d4c7a90f0e103a8d3c4e108d6124a8d2c7910f8215943288478a3470eb420751a188d6125a8cfc6710d5d46760bd81b4a3371e0c3da518da31a16ea8ccc79308f1465e3eb85bca32b0a0c1a845bb8bd616ea8c9c5550b9d464632f86aea31f07ec1bc518789c6461a8c6c7d10f01462e3c884f323131ed428f518782f6135a8c2c4f10981460e8a987b6a003020c043914f08c640043d351818bba1aba8bfc30706f945f63fd869ea2f7079c29351798ab2155c01b517788d61352181c087010a16ea179c2f3060545d632c86aea2e7183430580d722de11442a051718c1a035a8b7c1f903e6035a8b6c5db0d5d45ae14185d0a2d30a0c1a551678f0e1ea28b2c3010c91458e10c828aa2c3021c0409158a2bf021c0429150a2bb1ff43ea515b85f20dda8acc4470819455e3c691558f4e454e3fe869ea2a3152c2de514f88c6130a3b5c0690ed61d9c81190a38df2003c1224e6b811203c406b4e31a14616226fdc05b014537d66fa81c31c6137d66fd8df5039639aa6fdc1c9038a07346fd4e31838e071471850ad83a603fc856514d8ab6173a8a5c2c306de1bf43b08360a293139c0db51479e2e45161ec8f10a287013c051514185ae18fc2178620a27f022c283850301ae00940c1513d899e048289dc1c9064a0532883c5db220d44e629a86aea1a7157c8695137896e14427c1c42d0a2d3dd67ba841908463dc27bacf83082e3dd289ac57d07a544ce31c830ca263015c051512f8ce61aba6f5cdeb02ba390a81ac4e90d5d0e5e1cb83950cd90b2604282c9206944b60d580a2a25706ac35750e1855e02927e2d0e11f8944a630586bc8e6f083484687370485449e1c58fa8a24b1764891c6030ba5448632286aea23f036c01d807aa23b042c0b6511b8a763f2288cc1c502d9445e2f082b8a22b03e410451138c0a035a888c153221f00cc1e6510d83d602543758728a21710dc1ea5109886e0f4a883c5550ba9441638286eca20717642ea51018222054a833d06703d543fe1c590fd886e0f3287dc40701291b360a785930d9943de87a90f6a1f310ac22a50f781e2115a87ac6410d5d43ce1c583cc8af315e435750f187160eda877c035077143b633786aea1d712740a850318dea40c2383c7070d9909f607282bf010a0a4c01d827ca1d30ac43574fcd9f9a08ea873c439079d014e0298208a1cb10ac1ea50e382220562870c20709ce06d286fc577077543763d08656a1b71e8c25e50b78dc601ea855c0f5014942662bb838b0775425607f8200a12740ac03d439187220e3c336508b8f76147a835c13709d206ca82dc2c120ab037c022829d2095414e07f84548677015c0d3874686670ccc332833aa09b0a34052504b8102412a37dc0810df540fe04090aaa03f01a480f503b80d240fa407c0dd20b5202e0288208901306f481d4807858641323ffc08721251fde16690988feb01ac83547f3883e414a3f7c1bd216d1fae0de90948fc306f484547df858e415203dc06500f505b6041816c848701a412140978102025a04cc081013105be041816e82e3020c0b840938102024a1f6c08707d90f2e03583ca848f01a4123424b80d2092a124c069049105460338150829f019c0a7414d80ce05321f5c08707d5025604080948fbb111c20443ef810e0fba3edc7ff0fe51f363ff87cc8f3b1ffc3ce47718ffe1dc23abc7ff0ead1c5e3ff87168f871ffc3e1478390161e0a3a4c80b0e911b2e3fb86ca8e671fdc39947058fee1c1237ac8070de91b1e40386c68f7b201c3ed4777900e1dda3ddc7bd0f751eae3de87aa8f431ef43d047978f7a1e5a3c4c7bd0f111dd63de87748faf1fac3eb47cf8fd61f3a3c3c7eb0f0d1dce3f587728f8b1fac3e246d3901e1b4a3e8c80f0fa11f2640787c88ec71d8c3f047b18ec61ec23d7c7af0fbd1cd63d787348f5b1f743d6472d8fba1cb2364c8090d911cc640487308caf1fd432b46d38fde195a00cc6d300311b3636680188d971b2c00c46c98d920062363c6c7003143660e282c906c141fe03281bb01ca058401e818720fd4076034901ca073042c0339038a1ab06ec86a4feb811a3faa7f2c08d1fc93ea60398fa89f7303fc7dc43f7811e0fda054c0890151029604480a487f3023c1fc43fd811e0ff2129c07104a50a2e046828a892719cc249415980de)) (q (ReplayFast.packedGroup 6 0x310298ac03b20514c4e73b80cf017a4c4c22a8dcea62739dc9898e77019e02f498a5313828601cc25a848d26254c66710815f1d154c5e713815f1d214c5622a8f46a6274b3c95a50df8052006c86f5105a09a0baa726c0bd0036028a6a7c1932209351e6a38e4d031a353a6a3c193030e351a983c6a10db23f6a73bd30707ba39dc2218449028601cc2598f610052006c47b93118b4e0ee2987c15f1d354c362b986aea61701cc0378e0102ba369a984c6770d694c1e0398e7700da4bec6844e77889239dc22188f6a60b16b4137826b0afa335c65e9303841a4aaa980c0290036177c1dc52ff891a12d273bc3d707b601b473b8cff25f7050c25952f78d5e4bae067802925e14b861c283ea9cef00a400d8e770b4e0eea73bd2f7019e032c33992fb25d64bf428846bb80e201b4668806f19421a4c35d86911cee4b8467b52fd89c21aba97dd2f7091244ba97cc6af25ef00a400d92f58ae60ee2882c095220a04a2978c5d907f1244e9778ce4908f4bc446341438286244c42352f38a921592976c46120114b76180837ca56f0f7471949138b564ada467c06d19c5232e03988cb07b60f746ec48cb80e601b464583d7191122ee037806d25b9050e03788bb0d4e01c419988bb0d4e211c976814307b60f74039806f1c463cb40ae848d1b99050e45d86a7108e01cc03681430892244c97988cf0b3e232c1e48ce4a5e7051c97949138b56244a979c8bb0d4e01bc0368c968287231c0a18908a5e31124467414380de01b40a38c96827f050c09f9032a5df0f6c1ee8f2ca5db12b445d52e1864a232a45dc84725d64b841a2834311754bae039806d25cb345c1ed8f7c9177032c05e820700de01b42d592b725d64b946508cb711764ba61928cf6a5cb01cc03783db1c7e057c75352b7907e11244254e7780e601b468c85831a11211e95b92e925ca033c06580bd00e601c4037806d040e09bc13585a30b56116c6888e471de63ddc7648eab1e3a057c1608819108e0f1c4044e0d9c1a33140af8e76a5d701c4037806d19a238540af8e7ea5d30d1497252e780da345a972d2b725c23d32971c0cf017a116c7c352e1819e032c354868b0a2d4b7696d92dd190a01bc03692df82b6325a96ec06f25b601b465752dba5b6057c0b08d96a5b7368c0ae8dfca5b3092c3888150a5af327c0ad8c8ea5ab057471252d382be3a4a968c0bd08a94b3e05e80cf08a936b60ae815f1b594b361a28206a59733b4714815d1ba54b2635c92c7a116205a95bc6a7256d4b16271817b036122ee46381e711754b0e9578fe8a583057c0b08d9ca57f1abc27483b6910f221c41752bd89c61aba95dc07100de0c4c19e52b7a56e033c05e807300de01b42d185ab08b6389479d8ce9257205746e7848d256520c61928830a573211c1e4883aa56f033c05e8029003616ac22d92b70b520eea95bc06d19d201cc95acf3b25670f6479852b1a4d2462286ec68521ba4022957c7990f654ab606780bd24854aae160901ea553199c3358224a54f0c4c1a652a583aa054a951c20d25430b3c122529f89d2124294ec023005200bc01a8f9709294a6e7e783d4a53310e41ea5297871a0fda94ac6930d7d4a4e16280df0df14a4625c8170a12f07341689096a51f070c0858150a51b019c0e586fca5170e6c336528989a23eca7d3c2c7049533d602f83b897eb1ac467a836f06c51f7e2c180870b66084c80f82450fbe1d0417387630bf5171e21a85c707360fe2326c67b0cea19345f08bef8a061b02326c67b0c9a19d433e867917de2c5c35f85e70c1e0c4c5fa834b069a09dc0b58b8d1f423e9c943c7d70f514a1619f8378a507054c19e528192da27140928a9c910f21440928886a0a301bc828527f8ff61f042b2527d828e350c72384031c8549ee30492798d221af293bc68f06861aa293ac3ab24e7152c2b2527189ce1502937c6930d8149b61d38564a4d713c493586510c9a16dc81086b4a4d713c48e8925ea4d30eac8d252678d5a06cc0d88057014949962a485650812498e3c487c6a4c3152c8d6d1ad0b6d497e27884bca4bb17a42a885b6a4b7016c054525985c218ba92bcf3719de0f647a05255998e3b54929c3d91dad49467678ed90b663b82927c7c30fcd49363cc84a2a02b1a4480a524b824611ea924c4450c59491e047808b09c61362922c3852065490e31d845aa4833e7435b523f89da179c36151238bb2448a91ec3ad0caf195c91dc79708f1175e2ea85d70bb2189291ac089011a0c0491143e78112022c91a43e587ca0f9c819523989be080291bc54b0acd48d627381fb036548ce1f484bca463118c23d522f811e022c27092289ff31a247fc522d8d12051c09284a31fda11ea915c3e90b7941ae044802b003a022c83581aea45311ac26d52278d5a06ca912c6d70c59488e2f082b6900b02340448804a247023c0469122900b0be415b46db8cfa0cb434f86db100948864018f98a43f13c425f521d8fb6204a90dc6030c9140ae815814ca433016c05252178c9619442505215810a0afc37e50a1883a0e141e590a107dd484e16681cd0df148461068228a41f015c906c0f3054a0292905c5af0515482633f86b6a40f03f4902c1d301ad480e79983dd1e8d48066e783dd1b9547fe21c83d2a3fb191c2158456a3f70dcc784480d901a1fe28fcc54b1f4947de5298b7786a6) (q (ReplayFast.packedGroup 6 0x326c0a38d0b11de05a428180eb037a005405980630c620d9c20d84410b0e252c2d089468c6301b40398d0b11de03ac35a841b0c6123be039806d010e020c68284d1195118c6036807300de326c0de80630dea1c9c036807300de326c0de8025003604c40c2836d03d915a60318819109a20ec427867b200a1fe47ce87990d721ad425082cd064a106c2338752842b05a400a807300e201bc10a83dd07b231f433984a909ca14947bc8eed1c7a14c475280e302be06f4426883b0cf61a6c3fc8f9d0f321284232883d0a06213c98986b88937033c05e83278c82115a10ac01502d202cc477852f0a6231e4294856918fa19cc254848d10761abc426867b1032038c039807100de31ec7af8e371dce0f241e2849b0d3620043fc86d7042a0c9c16782c11ed618c431b884a98f719ec1ed869b0ff61fe43e08799242e1594421857518f531f6012801b026d31ee06680bd0036009c2ef85e30bb620dc42580a510560a2c2228d7f1dfa0a5c75f4c7980e600a400d86bb12673a6c1ed8e9c91df00a400d88ef12660f6c35d8c619ed214ec750493380e600a400d86bb1ec523be0398025003623bc7b1848d026d23be071856900e201bc1ed88ef0a6a24cc254848d107620644268e3b1e6a3bac1e483c50cf6126c34d87f9042a0c9c160893f84de3c4a499c0cf017a24a46308388925300a400d83b691df038c037802500363da4724848d037a437c0998ecb030a419c84645698052006c2b486bb891a0eda2b4c07300de15a41ed8f631c6614c498745698ad23da471b853102be3a722b4c52f0a7638ec0af8ea0870f3cc42978f3482d34bec1c380b3028624cc06780cb00e601c435d83db0ad224fc49589090cf61a6c3fd88010f821b5c0b488ef0a2e1a442cb85e70c1218b449748ef8b424b8a35dc3870166050c49980cf019601bc0368d17194224a449f892b1212145c24f86bb0d360e7403980710ff620043e0877302d20f842cb860911dd24fe1e489089253033c05e806d19fe0f5c97f456987b20f6c06780bd00e23d9c77493210ad2116a477c92f088a23ba1c3d2fb00e601b46848387019e02f40398f6107ba37121c3c0b3070e0052418c0cb017a01cc1008207030a069c1b4905b1b090e1e06780bd08aa00a400d83b7091a0ee41c388ee8b0301cc0388eee870f01cc2d3892f088a3dda00ac0b300e600a400d8015070e378c46585810b0b23bc1dc84450b4e24ba2c0c01500e601b464583871bc637946f3806f1b3614c46d3815f119600a400d83b9106e11142d3884a870f01cc00a8c431bce033c05e92cf0a560e2210bc52f08a9005600a80b3042e4b3c1c345698b061684495438787b6032c05e807100de36746e78dbb107e057c6d48207067e375419288c6842f00541ec83db00de085c1c38dcf1bda1a9c2988da901c64b040388dbb00de367441d8819109a0f2424d849f078a1a6c3fc8215064e0b346ea438780e201bc295852f0a66377c6de8d9f1b56057c95c83870926198c3358dd7067a20c2292c0cf017a0e2687a8456870f00a400d859d0775085e0378df11bde36846f0853b1b5a033c05e80290036115c1dc8599257100560368c93002a050c2598c90802b01b40388c8100de31e464280cf0a4a31f40de8c910a5e323c465841707ae03ac35380150792126c24f8217070e0c9c0438083191a31ec2689296870f01b40388c81058209bc641421780da324464286a700e232041068217042a31fc3df87f90aee15a434d893e864f06f480f4215842e0854369401580da01c4640806f18f2018c4108917064e0b3419286f920ca1d9c00a810d021e0f2c2c2858110e50c9e0368c868647160c16786f90ece0f2c00a8389070e4194193832310e71a6c36987f88a4b14c46484169873a151c2b78565125102ce06780bd00da146c73b88730166115464740b38a3621cc73b807300da02cc9678d06816705a473b8873016601b4967826b198505a60a1887300da12cc67540b390e6050c73b80b30a4a1edc38b81690ffa1a8442652ff88aa3442059c0cf017a21cc22a80b290371dd440140b39cee01b4688806d1cee344c674814325fe33f41c0804d103602cc1378cdc816701bc0368c9f037a01c4667820d01d202cc5fa481b80da0204041881918ea32ac0f081a110352fd616080630dee1bf495586c9204616142c0810d021e090c369813f0ff21a6c42640b380e201b466782c100de327c0de80cf0196018c05983c7083a091468787390e7a1b243af810b195613445fa851490e74bec439480f8106203a439ce77263a21ca991c7790e714c4e166909a928b09bc78e487390e64c4c73b8143019e02f44a2845b04d63b241378f1d109a4c7e0388ef3058201bc72380cb017a057c7558201040e06140d3836920aa36424a2d31f028616844a283c9122d4c867b392ad1edd4c7e4398e770286033c06580bd00e63ddc632845b263a4c7c7538201035243d298fc07300de38fc0af884c9b8b11547bb48739cee033c05e807310e611546f14873a62639dc014801b07b24b3c6ee8873077136c606580bd040d21ce0388dbb0286032c05e85630aee36c401f820d10e60a3411587330e621d3c370826f1b8a039416082e900f60da40f382071b5121ce05e801b014a34cc439829d04de3712439c873263b3f74350531b8052006c33986710776) (ReplayFast.packedGroup 6 0x208448b826b04de0c8c7738ebf1e1e08341204323819e02f4038806308ae18ec29d8e7b06463a8a63ec3db07b21d9c08680cf017a01cc03792b51c4231f422a815f0a763a2a631c06f1b3212746314c7d87b60f643b38015019e02f4039807100de4ad47108ed508ae31e43238f0098c7108c06780bd00e201bc031931b1bba36646db92cf08ae072c29d85350c8e22dc6d28dc31a5a057c0408004848309041e192aa98770b0480c4bf58a6a43d23b3c01b00520ee42b9810d076e122463142418582039403180050df201dc3b38bf50796004c12090648dab1b542264c37841a090a473c19d0145234e2f8858690631b6435048238be20d64904481ba59e14d461d410f90360f7a086c8230052009400d810d09ce13941db8133021d0436967810c821f01cc0368c911bca0f646ef410d90460054039802900361f7c61b810d01663ddc1ee810f1ec1043641888d300e201bc08683db1de6391c755815f18f22512469c0cb017a06a41004831804a006c27384e50265208e00a807100de01b446988e70fbe30dc41180b30846337c6888ca119a203b4160849d104209ac9468cc520460834974824290471f7c63e80730b0213b40378f771e2e38fc20c82c104d63b1c29e88311d4e1474411880898fb1f7c276807100de0f6c7798e471e3a09ac63c8ec90a7a4c7a473cc7d11ce0f64477852498fb01cc632852498f7319487a4c798846018c0e5849d1042001607282c10dea410436f800500f5247e0368c390d5d239e48f88e698c715fc357491f923e0d9c87a4c3b8afe252a61bc07311ce24266f283db1bd9239e0368c9091a70054036826f19d61f7c06780bd00e6191c22d8f3d0fbe01bc1ec88ef1c4e3ccc24e89471f624c5c41d47df80e6234c79e821587b63d1a0b4cc6307ba3172086c06f00da32dc6888ca10a3a127448440b380e601b46844015802a05a408687df01660f6c1ec821511cd24661378f32842b08547b6852b1ecd239e3ef80b3021a0f64477852511cd23be2bf8c5e91cf0f641ed80290036319c4738f668167005408687df016601cc014801b1eee31941ee88ef1ec102ce3ef810d00de01cc71f8169123214cc753815f01c63cf40598c371ec2010403d806f00e638fc2998ea7037a057c07186e50e5a07bc1378f1706de3d5a61bc10d00e605a448c8c651185252e3578947819e02f49808456923f02f40678456923301cc7be47df821a0054039806d0fbe34240368029003630e468883d719fe23be10a88e6901b203480248e7a5ea1aba469c06d19d51f7e0b4810d25ce02f406787df08ad2316398874c918702f4067845726023eaa45ec0bd019e115c00d802926211f7e29587df21e922de00d90ab10b7178435747df80da30e235dc60f0d7d15fe014801b0ce619c41dd42158052006c087c48f076d04360b48215021a14bc29a806d18761492086c215002a01b4014801b021a043c68983d70d763402087c01502d2085408685310a52043c1eb806d0052006c3ef857f0d76338a3efc07100da00a400d86bb199115fe42d83e50006105c05e806f00da006c2bf8c9919621a9c0de80eb107a334c16393050bc615d40528cbd008a31ba163c2c700da1f7a42dc06f00da0f942bf8c99196206f407586a710af105c0368063107a334c04282c70dea1ba442b885b260a1f7e31b92eb0c86340c67d87df19ad216e06780bd00da00a400d85e30aea02941fc8cbd18de33ec14b8403012d215e2ec85db260920f6066806d004e20f414585d90bb61714982808719f520f62f185e105564c140408c6e8aff12344944367804a006c1b343e5804a006c897813686cf19cc09b410f82d214a410a806d186e1abc10a806d002a05a4674810f091a33f424185290a620d9c037806d193e009400d813107ca15fc26881a11a1e101463a457f819e02f401484db24ce17741fc43e5906e23ac0a388bd075305ec9534367842a01b400a816919d2043c2468cfd0a6232d40378c9f019e032c014851907ee343c1b383a9106e23ac2bf81470d2622f21d4c06d019e00a41fb8d0f010e01bc64f81bd00e2333c05e806300360e9c1d4840518ea06848e680a51956337415885e302160b040748cc3123e08341f2457f906e23ac0a392bb11790d9e06680cb017a01b400d913f014632ac63a8189080a215a087c6a70961043610a807300da341c087810d042a01b40398ce50d4e342c0378c9b019e032c28c857f109a051c1b388d28aff19ec34d87f90f321284232883d028e0d9c462410f821a085403680731a1601c4665806f1936043c2b4c32519e1043e08788c306cf1a4c95d410f819e032c28c410d842a01b40398ce50d4e05a46858531196603ac0378c9b037a01c466580630a0623bc1b38917123219dc80287fb0ff23e7435c86b5059a0c9420d90650df2004c086810f20d21fc42bf824a86cf01b410a807300de326c0388ccb19ca05a46858531196606f407586a70a0615a425b8141028e0d9c46988b711ce077c42d826f04d6336465f82c1041a090c39c817b0e3a05c465448b780da01cc19f8ce486cf01b410a807300de326c0388ccb19ca05a46858531196606f407586a70a0615a433d869b10021fe43e78f9d0f32485c036807300e2332c6728367058218c61378cd886cf01b40398d0b02d2140c1b386b9116d0d9e036807300de)))) (q (q (ReplayFast.packedGroup 6 0x2f4038801b0ad2028c6ad4569837a00540c280b30326058407180731c9a35c41378569213635e22b4c07305820b34784452ba0c20b0480b449b837a317220ac1bd01c63172086c415037a01bc03981c11c823124059801502c2048c967852b021a22dc0db8828882b033c05e8455016600540b080e3007a105485b872a882b146c059801502c2038c0f5810d819606140128073002a04346a3818309be064c20a8d850a5e126a20ac073187a1aba086c1851c9902ce039806d002a01bc61a8ce5193604140598d09082a32cc0ad81bd029e1c3c395810d0ad2341c29a863101ba318a318c5350a3601b4039806f193606f40ad8c3503d6064c63145698a3601b4039806f193606f4082815b029e1c3c39580bd003603ac41e81ea898f147473b443f8326037404a441580e601b4684806f1936041406780bd0ad2105422a8d06882b36c41b4806d00e601bc64d8cf1039201c4665837319b20b0419281510e261d841b286b1103e03b420a90650fee0204654819d18e110560368073186a033c0658419087e10542208d0b1a0a24bc28a84c725ed15a6036807300de326c0828d090a7614c46838d0b104218c4036807300de326c0e5841900e2332c16080ed0ad2419240fc07100e601b4665806f1936032c05e90c903fe080468583730a76072c66c8cf11a0e0b0407683250832208483240b380da01cc0598d088ecf1c1438f444b8052006c27283b6816701b403980b31a0e043400a806f193601c46658ce5186a033c014801b0ece051c0ad8145196614dc2988d0b08321a9c35788370bc617842ee83b907f233e4682881f080209bc2d688f719b215f422582c1207520de20c807100e601b466580cd017a20dc41f82c1059a0b3c66c91fb2266343241fc83f00e201cc0368ccb019a018c01380b90df21d7c834901d19aa0a2c2e18d0d212e33c241fc0cd00e601b40138085010e335468285c5051520de05e807300da006c07080a518e11d9e086876709ca01b403980b31a0e30d43578837088a212c98092eb19f21004682483d830a064c0518c708f63064c8864767907201cc0368029003620dc1db83a519f102ce06780bd0166115a120c04301ba353a059c06d00e6043461a8bf5016504360368073002a3394036807300de326c06580bd1a1212cc0a192cf1a0e04349668cb2821b056c28e883e802b033c05e801508aa09043b3807300da04346728ce307ae33a236ac07300da32c465a84ff87ae32ca086c10d002a4312163c3d7199d09f663a83d718dd00561208767021a0054066807300de01b403180270a3609f46278c7f185a310c1638cf91966326c645853b0d5e072c683833b083231c4040804701c2101c1378cd905821b5481f862b051a0a4c6868cd50b860a2a163cc43185a01bc036842309fe322464c8cb1039614ec3578cfd06761a9c637808101c2215c41e804519a632f41638575260913fe27f853b188630b463e44ff87020f5c2118c43185a146c06780cd00da018c4658c31196a072c24e86af067631d41378cdd19021db43d883cb09fe15f42c186b11a2a18dc3124c8181020b0406f86fe98ff313c1208767021a01cc0368ce519c632bc1eb853b19d131f627685250a81318e63888b7819e02f445b8456989f043400a84ed03b61d9c1208c430a8230b42924c43804a006c29a84e509ce04cc4654c3180de01b464c83d7193d232e03688cb191d30b60368025003619cc09b8c2c920347b431645b392020e94475449b819e02f435586ad071215021f2c0cf017a01bc0368c2f19320f5c64f8535071109f61208767021a01cc038806d199633241eb8ccf0a6a01b40388c310a49090608680cf017a01cc03882410b660f7413e8ed71b723bb462786a709360e2213ec241021a09f46318c7d0a6a01cc1f28c430d5d31f606792d118c709f42d983dd04821d9c08680731e76378c0b486a709361aba3f0c3250fc131760af87e9a0ce01ea24dc0250036122c09984e7096909f62d983dd048201cc3f4827d041a126c1358ec48fd316cc1ee8767019e02f403983272569170636f807a84fb04343538015019e02f4137827d064e1ab42768541096509f62d983dd0482043403988251e2a16cc1ee806f048201cc08688251c7a005427680cf00520394160827d0fd215f42ce82452046207c946841f084e3dd47bd85c107f1025e14e8096904b14ec967481f904a0e9c40f427d819a032c05e80730036009c32085d90bc218dc975827c8fd3033c06680cb017a01cc014801b004e16b42ed85e308ae0fe4310827d851602947b88f7b1dfe09f46c145b384821d9c086801500e601c40378f2d1bb231747198ee50396318c7af80e70832431463e8e9b0a6e1abc3f4826f1e1a0b042d98243064a3d4a3f4c07300e23b94106826b1d7916ce03980711dca0b04031906920461be490a80811df635f415587e884fb16cc13e4c7d80e63cb43538dd909da076c258848b0a81318e06780bd08aa1d9c120807300de38cc086853b1d36057c21e8f2d07be1a9c3b9884d122f20043504367893a20ea191c26f1e1d09061ed83d90ece005406780bd00de090441d92b9093a38dc2d0845684830054086876707b20f6c6318c7d0d4e12c42458367019e02f40378241071238da120c079021a31f435384b307b60f6400a84230ece01c40e5849d02be) (ReplayFast.packedGroup 6 0x5341ed80cd002a02d44a280711de6057408290610dbe1c2c89d8f5a819b00540a6815d107600540a6815d016615a440c83d900e2018c1e280cd1dd2246474f914501c606f429540cd8166126c00a814d02ba0d9c06683d911de230a066c0b307b223bc0668f6c8ad315a424d8533002a05340ae80b307b201c47748f6d123231e48a24569893614e4059814d07b223bc4a5449b802a05340ae80b306ce126c0a6801502ba050c426449b819e02f422a80b3029a0f6c1ec8f67002a048c06780cb0052006c24d83c9093a127c7c3869b0a22200c8d387bb0776147c2ce892a893700540a6815d10750e1e3dd8526829b02cc1c3814d078a20ea0a6c38700da00540a68cb700e2334405a92e9103206f4036810500c617ec3a980e90ad105361c380b501660054036849b1a220f5c20b8cff0bf61b6c2d9814d039233da0a6c10500da018c0a687530e1a020400187030c6231da36dc06d00e24ba466845fb80e201b466882c10ad116ce03680ed0ad309bc66f449b870e02cc06780bd08aa01b429983671a2d0e1e03680b3002a048c06580bd02b632dc1c38cff07ae344424d82070a7214cc24c8d17093a16ca24dc123259e14e424c87e8870f01b400a815b196e30e40388cd10246032c05e802900360e1c688849b040233dc19292bf00e201bc35689292602124c42386630cd60cf224dc44b0052006c97a891e870f01b461c8947093502d600a806d016a0e1c2b4815d19d515a61c3806f1c4d0e1e00a8123016a22ec03680b300de0e1c64b83db104a4b521c3c015016a05741c3806d002a048c05a88bb0166233c1eb882519d10e1e014801b076e0ee4244857300da02d400a815d18661aba05ac06d016a15a43ef8ce901660f5c6718c33070d15a606780bd08aa01b403780b5192e02cc41d8ceb093a14bc67640cd928e033c05e845508961aba05ac0b501c6039406d80b307b60f640668f051e0235a42b48e80819b033c05e80cd0c8e115a066c07301660f6c95a80b501b635d400a806f1c4a04140388edb007a099c75b820d017a00a400d83b9014a18c42b1828d0e121cd411540b5802a00f403d80b5019a1f7c2c0c57f070f00a400d8327876e08fe1dc84892619033605a80cd019e02f4037823f0db6389a11fc0cf017a1b6c05992cf0a660d9c7a640cd8dbe1c2c3708015007a02cc091807100de018c40c823f10363a447138edd10521fbc0de81051e8a10741c280cc847f005403788190dbe1c2c37080b307b600f403880631d1e389476d87ef037a04140a783c1078a033606686c8821b072c24e814e819b08fc37a40b58dbe1c2c05983db07b200540378f331e62388408280b50a760e1c745849d0fd502d605983d900e23b541ed8f310dce1b4436f87bd206e033c06680bd00e601b4013845b255a18a432392571e0210942c182c505d641742fd828d24163be2059c10d0166005403780731c46057408280b5064e209479d80e70b0214c43914581816604340398015016a01bc711815d064e209479d80e7020a1604391cf3f0396106403780731c4601c476b806306663c8c1668325103a1d4a2c0c10d00e602d40378e23064e209479d80711dae13b473b8581064a0ccc463458180e63c8a193c0731e7a0436039826f064e3c5c193810d002a02cc01e872302ba0414410858120c21b843818631817a00a400d80a3076e061431848298052006c28991a7076d2086391815d007a01cc2c090610dc21cc41358ec71b0a0834014801b053a08ac2b183b88e4701cc0378e3e8ad315fc06780bd003644b487b4327802a02cc05a826f00e601bc41286a704d620bc0ae80791c7a38647048e2d0ad234f47268327033a041c6fb456980de01cc038815d1c2200f405e806301020a742b481852192484472087330832484a2b4c20d058241540b483690dda41a44108242864f01bc03980711c220b044128e3d017a018c00d8e4d033a0c9c6fb87230e42020c0e286d101721104882432780de01cc0c2819d223237da0b4c29d0125043605a80b300e60c9c08686a7096602cc03980b5064e04340b485370d5e02cc0398015016a0c9c0868537024615a40fd88870196009424b866b08d6207e0c1834c8ad302d40598073002a0c9c08685370d4e15a40ae884d020a00f409180cb017a07fc0c288330d421fe440f8799107204a424b870108be20ec385867b0942072c0a68821863a0d1a40fc6a10ff61f0440f83531055207e2f185dd108649d4424456980e601bc95b8e3c864f033c05e83270ad11fa60fd88868ad34b3c29c80730ad21aba36dc53b08a915a6339911b18c9126e06780bd1f621152086cf6107ba3dda05ac073016a3a34086826f1d09043600a807300de02d4700810500e239f409180b32616418436f870b22763a5a05ac015016600f4039807100de0584086856909361fa405a81bd037e388c7088e3d1c320f748308e331c7e1b7c37086a7206e1c0c49484770252004c08482430db621323f4c0b3002a0584071803d00e601c403787e91dda38f478a810520c21b8462e87030a3604a423b84ad1eed1fa6059801502c2038c01e84c70fd118c623b8128893715a405980e3002a00f4039806f0c62131c137849b1c45131e28d84c68c630434039826f1e7515a600a8193030a01cc05e806f003615a40518d3c8ad3061400a819300e6)) (q (ReplayFast.packedGroup 6 0x344103445d88ba1a82647d1ab0b792f362f48bcc991b0f242c34c8b8aa217dc2df4c898bd60c9a643c4f30a41320e10c857a9903401434d867b156d31fe1d58fda98fb0be415d4c7989ae19743574c758bd63e7a638c9cb06aa29f2637d00b1561318e2dd85eb0fae205435b4c61939e0d545404c5d8ffa4012627c4b10a7931262f89208988f073c06b4c43a2ea1b0261ec2350af530d63fd9004986346ac2b34c2fa2fa1e443e984790ca216f2616c2350575309e8ae85ba97eb29dc4a5c3551389251e4de835514dd25164e4835514f524fe0f3895092671b0c36086910b0124be34586c0925746643ea492995be17dc576462385b6188a48fc6770cfa29aa48cc00501ad241e2d0862690f745742de485190a20d5443d42c980c2421a0e2c1c5059123de06f904a819703a406546db81ba1b6a469c67f11a523be040929291d70e9c93248e780d2484a467c0fb1015131e33d84c682d3073c0b440b38bba02ca04bc045012d232e2f5926a918f071c94848c3807e484245ec0e121f522ee08091fc916f1184916488782164212403c0e9100d1ffe20e87fe8feb0b2c3fa47f380d61fca417c4e3105d1e162708784847f075c11f45b383ae16ca21fc043087d215e0e88152909f0464952484d86b23ffa425c0f521c11fbe03387ee9093176c8c9484783ae44f22e4c5c91fd5210e2f085d9107e210c06180a7014a20ac01183fc908717842ec883f07f60fe44158023015120fe4128837014920f62d083d490770fec1fc846b10730e3424b48378042008c419c28b01aa0fe2417c17b09b120ae356882982f6135c3358350904b0304061828b006a0fe2410c43b103b0b6c06b481b888e147a40cc08712223e4449147e98cca0d2a3efc2e106f51b6636c8f9a8f7b1ef443685db10e11ef62f185dd12791ec60fd92708f0b05ec1b347358d7e1c8e332834c8dab0c4c19a44c18982220230fc4a90d51130630f885f0daa22ac260873511360e9c3914735810e020436a88ab088a10343c087d10bb6229c92e859d113d1c8e0438081088a10343c287c3053615b230fc0870102178c2ee861e8dcf45547c846d5810e020436a44c1810e020426088ab0dab17642ef861f914e220444d915f0fb21e241d3840e89831b54453861f113e13048af859d1135130630f889f0daa229c04180870fb21f4c3d587e50c5e179c2f588b924f213b426088910a06225437388808c3f1b5445380870bd2187c92e46d59102176c44d83a70da91b9e22391610c6a1e243f646d5810222042ed889b010e103c3c287fd0f8615943258549113e168c34d88b08c631a4435f461f8fa61f94317461d8c6a47b4350458581ea029a2c0c43505b6172c310457f84263e9a292c3ad0ad5131e23084a4893f0d5c506449b89ca124a23ac6850cf61a04613427d807609f2225c20d059a090a1f2c0ef22850f1626f836788d6135a193c6770dcd0c8e2c89298858f087c7f2427d81b641f403d423f8866134428a4169833e48e40c1414389ce216a066c03d23c102d630e80d50c3d02ce14182b480e715248e285f1238101c6041810b038640ca031c0550411006e33c854924fe1a7200ac5832541001600a8005016601bc00d83d91c720f6c45e8e46803701bc0368ca0802b01bc0368005016a02cc014801b00e600540388c2f192a2094031823f1f9101c606780bd0052006c1ec80cd08aa0c9c031401580e6001405a80b3002a050c0b080e307b600f403780cf017a01c4014801b08aa018c70983b90ac615dc1378e0b1c36083484686e10dd61cc4065822b209a35020a1c06d000a01bc03980b3259e018c64f84c70052006c2c240cb832605a2039c005016601cc06583d9019a14d429240cd80de15fc62340cb80e601bc0368005016630bc89c894707c901ce059800500c6112c318406380de30c41ec83db1c6d00160598073019a160406583d907b600140a18063126614c413e8c6080c702d405980cb07b20f6c2c0800500e23b9c00a815d00c611d41914143819a02cc065801502ba050a002c0cd104a0054065815d016603340a180150196057440c80b307b200f42c080cd020a02d403880630a5e001413e8eeb08ea126a13ec015019605741b380b2800b01c40318ea11cf6072c211849d04de001474140cb802a048c05980b5019a1604163815b218a1a9c03684b10ce6139424b846b078a1b5429880cb07ae340424e890707ae033c05e806d0052006c47583f719f6100c25c827d11ce329a065c531019e032c0368029004a344c67e849d120e23ac1fb8d0f09721014655827d033a060a1e2c06d0a7614bc63e8cb8858f033405982c70287050c25942c7819a02d416386a710990b1e28d88190b0203340598015024601cc038806d0d3220ec95c84b1093a127c27284970d36198c33388010ff2165c36b8f9d0bce1ad44278609109618b4317843d07ae0b1c68083c50a6232c2384c46308f10e1e1c3880282870d9c0a146e78dba1ad21e2c15b05820f1236dc0430f6116062c080cc8c6315fc97c43c581d606f40828063078a0dc40f745fb8a5e44da2d9c4d1030515a628d84548a5706f40749040878b1cac393870f0dea0f140a742c780e201b41638cc88937038c45e9093021a24fa23ac1bd01c6041483082c10dbe1b8c38590370fd60f241e290a2829b11d433640cd8166) (q (ReplayFast.packedGroup 6 0x41362a590050ff61f043e98567052a4542825cabb19aa2b1a6c1cd8310560f8c7728ff5209629fc66a8a74a097405c66a903d86a6283280bc35314053fd65398f5386a62802772ca0f06a62a0273bc30f0695360e772882b07c6360c56c8a931cee2b0a6c1cd83158e2a2473b8ab89b0719dc7a9854b1b063a0e7418a869ea719dc6c18aba9cef118c73b4ee590560f8c56d8ac508c62a5473bc3ad08f21e543e287870fae14942079151044e024413b82b8832339dc0c88ea09cef20ac0c283fb085210d48b28191128933ee145834a920f04944bb4191905606443eccee507f506464158907030a0f8c1fd83fd0186034c0198023071a028c09c819104ee39da0c8c18522a21f6467d83550f56453c536818f03220eb46964e7783060d3a483c82b120d345e7738abd19ae2b22483c3e3030a33ec5fa8c610b3235fc68b8ee69057241c2f0882b1cee26f64fe8357137939de4838f531ced3fce21a86c29ea71ab47a98825a5d6178404786c30fd210d4306882501ad3fae13b91509cef241c2f0882b1cee3f964e48fc98bc23a8273dce7b0f8d3af618991c90d1e0d0416383349cef241c2f0882b0bbe0f8c75e8f5f1f4e0eb4752915105320a5473b4ea5875a3a927d3c35713753dee1a98a6c9d7b3af44834f7989e61ad2415c6ad106620aa7bac357138d3dc6347834106693dae2ef8f5f86ae271275ec5df0bc20f8c50289fb141e152c1d68ebd075a167c73e8a0c9d7b17842ef8a050a963af48d64f1587923c527a9c17f2172135a78acf150d3d3d163e487f89e2b20043e785869e27152433c8fa49e1f0c1c1bb4f0d8d2a0ce2269c4d30cd93c2606881fe9dff0d4c53d4efd86a6281277dc3070c913b1616d834a9d7b40f45074ccb8d161af2617c9b506a626e2483cc2f199620a476289bd1d8a241c75e4eed887a179c3244ec5999620a44838ec51dd93be68be87c124e53bb64da85a707c6272471cc9bb138a0eb42a58e391c9b159414c8e4c9053138c4144ec5920e3b147504eeb87324a2a772c30719153b166658ec51dca467a773c5510bee16da762cccb1d8a3b96265834e9d97167c5034ec59d8a241c876849e9d8b241c74b854b107e0eb41ab8e7d141d3afe3e185649d2f0d5c5024e858e6608a241fc35713f520de1aa8e84906720cc41b883f1d2d332e66585a704ee0f8c5418aa1153a152c8a88c430fa93af61ab89fc9997241c2d3827707c6332c63c89c918f226ec4da89c5075a4544752c7d50fb21f0c3c485250542103a665c9070b4e09dc1f18cca9d471a5436a4ccb99963a861ab8a0899970d5c5028ccb13f53a5e0bd813703693a161ab89f8906700c401988329257016405149078b5630bc7428c791256241c4a34e85985e31e449589071d2e3a1274ec0230145241e1808c8b056a0adc02c80a3018203d44834e9785fa384a742cc79128a31e46a38c791d2e27144e78e8513753a6e07a80a29d2f0d545408a7714da3a162a58e83875a39f62b28fa3200939ee3cb847e9cef1494726d263081d30d68d28c349257169c4954e3393760d545364c9f89be1aba645c429193d310e3e1926c91d7110c475492b925630be62186c109961c8a495c92b185e322c1f18277154245443ea87c3191f152c9368a82991731e464589c915d22a3c1d68e3315ce43b426f8acb151e2ba44e4830107c6323c3da837b03b61484724c4f3156138ce1d6867707c645f4647c7830f2238ca645c27707c6323a617c3e315162a7456d8c2f15b243b426f8ac71916167c5694c8b95aa09dc2fb8c8b0cfe1f5c40a86b51c7b13cc5564c2f95b62b5413b83e30cee0e946174e3b875a3f6a495c3e318f209dc4a389451c720d545368a7714e20eb48a88461125538e64dd89c519970eb46654e3388fe06642074d4f9a9e2ba2716c39308620fe270dc66b069931e6271817b18f138661cd8c3c9c2708d415a4c3d871a30f23f4c7e90d8138467f9914e920f241c8b24e0b90a60d5443e4e09885214f2700c08f1f2e1244249838d025a00da6fbc4f90979379e7cc8a6a9073023c01b81311071378e8c185209bc313bc3ac4dd989e62f726eac33f0665371608981309b871e948c44dbb8066008c09b4db98fae4542067c4f9156100a601480ce9b6f0bf415d4db18d060d6435b4dad89f22aaa654cad915de32a45674da78c961a6a067c0cf07fd36862a8867910e536763cb87c69b371a442cb4cf9953233e45504d83a2aa335a6bfc9c706aa29e267dccfb138135f667e8c5d98ba204a6bcc1d51ab704640c14d4f86b2299268bc4630faa1f643c987ab1a2d351e4e6835514fd35060b592a69a7b12f427c8ab299f333e45534d17a29e063c23d4d159586232c5774ca99952335a689c7fd0d41343e3fd86a09a1b05ac1a64d07861e0d32682c7d31a071f943164d01889218b2616c2f9185933f633f85f10d6933e655188cb15352f3e67c8bce99f70d545394cf98be22f22678c5eb0bee2f2a5d6c4f109e62eb266ec49d23bd33662f585f715bd335e231925e99ab118c92f867722a9323e2a58c8f24e9333e2318ccf229d334e55f8acb15d2118c92f8ccf9fea11e2665c54b191e1592664d17522512f9627c8be4998717dc1934cbfa34a1fea65ecf9d109932ce9018cea9957049483b4ca98a96465c3d44ca784d60dda64fc4350c913256808847e9927) (ReplayFast.packedGroup 6 0x1e9436b928b251a4a441a6844703424a62950c37904ca0dea94cc63508a60a7c6c851d195722aac5448acb15a22b3494c83e909f2474294ccab915123e845655291951e4a44543529389d212cc24c52918f1a3e84542528d95661e345604d1595d62b9c5618a9307d23452945ca0913f63e845005283869a0d3c0469216a4ff13b49014de18cf63782935c4e924cb19c49865257811602341a7523b88763f02835c0bb018a081c835523982ee0d32916d2a702ee4a9c84d817302a5485e18c831b006d485604580890369484e33e867b15e948462749198a4170d3c1a6808d0cca4782901c7230d8147f60d881b501e2081a8fdc2d3051547be0eb90e0a3c315841a791df85b61afa8eac67b0cfa2c4284dc3130d26426c19e51c18cd6198c1a681d7235b14448d5c43b0d7d17261a585c90cd9409e094902703d546662598490a32f11ac917878502f6136c21990e10a2d464e33e8758a3130e341fc51838bd64c228b2c3e9119545162778dc31f21450e2a885f723a944fe133857aa27b07dc1bd513b8be23f8a899c313250544b60b58fa0a23747bc802510d8be218b287dc4e921ef177c8cf50e181a2158286fc9012009428e480869e9bef11946fb50878d1e0c4c81ec34b069a0b1c0b9817725053f9613b91c89d4313cc28f483389c620cc4144e198792234a664c7a70f3a3fa2599c147068a38a2499c79d0f4d23ae49987e88fb319dc33e8b328053023c0c886731d4200a447587b107c638643ec87b11d420fec21a8429207a3b9c2f08acb157e06448438ae91fca3322843ca7b0cee13c485189709c33386481e47d995ce167c3ec503d8f623a841fe83fb01aa28241c68399086a10a40c8808f19a63bec356849706ae40f44e44fe589d2251270cc5e11c323a860c884e10f0a1ec43398fe50d5d384675089c89bb313c46ec47b18b561ec2412c35920151ec60c88673011e209401487b111d71394708854107f60ff406a80350066008c1cc838d210e20e23d8c7b107c6437c93d8a93159e2b842d388eb15b1437e41287b107c62b0c5678aef09e2335c2d08ae0a18b06841a7503d8ac2066c8484e39a07a29fa700c4f909e22fa23d8c82507f610d4361882507fa0e640118033006a0fec2148029032238e43d88e0107f603541fe843508523b9c01980d3011e060c2b04f759eea281a7d3ca0f06ae273a71cc82507fa0e341cc83fb085203540c88673011e3e9c41283fd004600d401481911c72380627484b31c01428e0f38de29c730f8c6308e390b4235fa84dc2c706951ec627287b11071424e7cc87fb0f8249b27d3c4e50a823e9c843c49703361abc2f08560a10b110c28f4fa781a613947d3504b8cd20d2a412c1910ce613843c286af0bc2209474bc49f139920960c8846b09c2135c0bf86730d5e20942ef85e10f0a3a5c4da89cf138a0f8c8264e97832211ac27084d702fe19cc35788250bbe178474b854b20960d5c73b89faa097178466a4ff3874e3be27eec4e108d612448d38fd5871a33d27d3c0c3085207fc2a04f8b81d24c0a7b5c6730bc24bf2415c06100ba125a0c8c191154216ac4154f638cde0c4c347866c9907320c1454ec395322a9c54d8ec3153d3bfe2328a2a9dcf17848b24ec389e2335a741cfdd2009355618d834a905706445528e831aaa064493d8a9f0aa220ac54c83e3201a1fec3e991510b6e09dc2f386bd0cca2a5c2328a83201a1fec3d28fa102d60d42741c1911aaa152c0c88aa7154a2a0c73bc3a71cf938e677387d50ffa40326aac5a71539345e1a989fc99af3b9c8108d8299a73bfc5044ca9875630be93a923b0f8d20de2308be2853320dc6174191832220ac7f983fa832320ac7ea81910bbe0ff41c68cd70b3e0a645748abf15aa2b7455883ab09f20f247b142999056064414c8cd707f60ff4214859f0bc2035401a828b07c617842ef8e771952334c3d88fa71ed63a941ab8ee7138d335e41581910d5a0a641fd8429189d0a660c885df07c60a642cf87d9105606441fd84350532167c2ef842907c6345a669ca011c72281a654cff51c72210e53c8353140d0a6641581910bbe0f8c14c8ad50756334a14cc3e3105606442f088430bbe0ff41c68023006a08ec7c5904b05322b3c5498a0d158632a427883ad052a3b0a14cc54b210a3a0c66b8a89075a3a948a8829505323552842ca0319ae2802825d04b15b13e2e1f18e77952a2b6c5078ac5075a118c23c8ea50f2a45443e282950a4933561ab8a0e832316ac0c847d995aa2b2c54788eb15b906460c887d919aa20ac8428e11139228243d88efe990715646414cd590561f6466a4e199c320ff266ac3e315d22afc5738cd515951f662d587d89c73118c2a8867f1dce1f5473b87da9a2f38e47c58d170f7e49d268bc7a30fa2345a7c5cac715162aec56984f1088617dc7c54e3995a22b6c54a88eb15c51f662d387d89c2310a41fd47d9a10a1f640c8882b07c60fec1fe80c3085200cc01180a5210e424c70889cd141a49c41a981fb14fd384671c84e7026e06d4802816b1c2138e671c89b4a12727043d88ff4a10f273c3d88ee4a10b20ac1fd82fd191541f640b8d82a02f405c53a4d838bee19fc35a47d98b4e20ac3ec8d82a0ef1a7c833c7fb20c31f0493a505d875a469282dc2511d45335e231854b0cee335c3d387a90fb61f5c18791d322a1))))) (q (q (q (ReplayFast.packedGroup 6 0x13e45cc534d89f22e1a99fc92f26b61442995c147079238fa810ca5f15a24c5c5664e1b82f6482c70d4ecba0424d92680c523202d2c3e0b581b08d971dd43e345238d964d4436e852315b64d8c6ec8abb1d7a2ab456a8a6112da11947f4879b0f4a497c1f48a8a8a471b2c75e935126c6143c2918ecb161e3af47a88d00961f3af476585ab161d473e0a389629ea3475c0aa831b06993b2e5748ab7152a11941f4932b267d34062788ab114ca4a944b8879d028e1edc725852103b61a9c1bc4b0f89e20d142d180b519b23d422b5c14712e5148e9a893630d962b149458abf161e2b045008a870b3e2af46c18cd70bee204440b87c10fa61eec9b2829522fe15ac0ed84010a452c3e562928b0bd62c3c40a86d71a012c3e98b8b0e9c37386c8704c31a39e16e2365d34d26a21b2c7658c30a6db0eac5c24ecba6de4ae49b684f106a6334c8e883e919ae3b2a9b8d00b06da14829b7ca8114da334c955854b07d21a042328f910f4e1ea43ed87d7061e474c2de4c31a6c63fd2365d35126c630c49b783530d9628229b7d35126c63d4c618ca730d9629ea590c54b0c5e0a4414d8c3126c92c3e5909087161d2c8634086b50bd6421c590536d86a6283a9b5c4f109e62f829b4cc0b0f1a2fea9b3c4f109e626529b2c54b0b714d8e9a892e921c3138c0bd918709b6438494c536182f60d329afc3ab0e114ac622492b0a6bb0b6c7fb4c2f8756118c617535b9fee10ec4975359804200c409b49339266128a9abc4330a214d565ae835314814d4e94385b6a6a3482c0bd91eea69f0eac5008a870886147c3da87c10f0614941508410a63b4c748fa534d8dba3bf2914c4e902f648a29a5d19b08113bf677e8a769fd71f1c3ba83e0999f0fa41d68709199e1e540b587d71fd60d429a4c465199313bc664878ca68f36742b6534585b60a2a722cad114be2aac4b5814709f239127b2c3a51ece3d942018d80a68711142045341836206cc02b8136a67f2adc4bb8a6b25223fa28a3d14719bd4cf6223917a91b30d4c46c533b8cf6455a99cc29f0536355a99bc0d308a94cd62f384ed19954cce06a82db265d4cc60b9843b0a214cbe28886c2a65b04740aa5311a622147a961d2c30a3d11660698458a65724cc7c8532988660fea993c5eb22354c96514932186a62d128c5d18b1fb54c7e1fc8023026e4be27fec3a508863ff4384531d8f4e1e4c384517f868a45fa98dc4f319f94c463dd87eca5d305ec70d5221a5f241f602d81b49c5b11942778fe89a2b17ac6d84cc38f5641f2641c2e50c5d20ce3e487e28dbb16a4641817b2416320c0bd8d1524421b745758acf1526111c5738aef106613b4953931b14d11b76641817b2416330c68a8c8302f6488441984ed254e1b747168c89152a29ac223867d1fbd38b69538a8f0fb24c4236ec17b25d2138c57686770dba2b946c193091c5a2b7a661cc8302f6482c66188130ffa4a9c7cc8a5e998734546419221159a2b2c4198cc315a14c6e96393178bd61a0c35a4e2d869e0d342f382c70cd619942cb8e2d09b54c462238fdea61f19dc3ac522189c643da808c43307f136861d28fda906705ec271883309b133e6276882e998713b48c14745a21a47b4806470786221c1c09346cb9dca459495c427b841e1b2c3a2827a9907345467c901119062a4c5528ac326162b9a641cd1519f240449878c83150e29741d28f990ff61e447ed8aa89907320c23183a5260a1c241f4879724422992641c463151e295c33e92b919862a5434f88010dae320c54884490eb248fc3164c83951e177c87b9015151a3684187834d0696067c64182d306f549fe25e927f0985330e33e84f10eb22a442cc8cc315194c3e68a8cf920222a0c54c844315420fa48a28a96a61b3e6452c4dc389e2370c92f50119512297c5678a9b20222ae2985c46326154c161d2844326094c2e1d2844307d24c1623c840926031e1c3ca5011874a19f480852ff874a40468088708a5f70e943844ec38cee13c42218fde99f348b467c8ec325f649ac7fa52fba5fe1e9c6a092faa5ff1e4c38492ff24d70cfc93552ff874a4ae297dd21f229e2a541f48ae89d872a2455c8acb07d20e946a08cce99f334545418a9915420fa467c85991d854be60d881b501e20292935d1c9058e4a9c0bb926aa5ef118c7d052f5888e4bae2f5862c9907320c14591dd804200d41db45538ce2154c8ee521f88c6487a68bcd1714dd4ba6334834ca1c3031487052e78a1e3d32971d21706950a160138225050a035a96ac08b069940b6166832502ba039481652d18cee19f433c8b2ea59f4a9c935c17323c3054c19951998ab208bc2bd4d15a4d634548cc868b259e48bc0bd91e0a59f34548cc91ef8d161b047fb843b0a2203148f752cd8f1a13bc6e152bf87f6470621984351995466627491c108d646628e0c4e923824662952cab112e2299495292bb88ca3fa295ccf7b13f549fe0b5927ea383470468a52b78aa217a42dc52b58cfa19ec52d51c18cc6470436052ad86a627da955c9ff06a629c2952cabf232f13bc5584d1589d2465c68a52998866145a68ac5a91a294a469458ac509de2ada945c4f309e22aa2480c44512013456274928b1a294a3654384ef1509345627491991a1a3452945c66b23314746505835314f9345694984830cd6117c87d91d11a2a32048e887fb1002) (ReplayFast.packedGroup 6 0x236651a8a2914a521be43d87f116ee21ec3f88b53199e4c823f8c01909ce43b42f29087069a475c0b9816b25aa236436e893310de286451e87f10d12256c2768e4492670ed48438873257e24cc4accccf13f524ce5098a2b143e0e9c1f48959028e38d246cccd311b2118c2328353168d236600c84e721da17941a6817302d6421c96a88d9199e3dea46cc93309da23643f8493386a62bcc5a386891266051c4bd487b90e63fd23f8c4e722e61af236ec4631dfd16d62318465177116c68ef834a8ad71a2c52243a389d2124a0c8d2871f41006600c86dd158e1b7400c8ad50dba15ac332830f0cd6064400c83a319862aec56d8aad0cee376434f84650ff61fe43d287d30fe23e747c885b50b6230c22b5c6dd26c2064400c8abb23aa2ab2291c35926c5064636e80190a462b6200cc191159615ac0c880190626297c33e869f0ff61f042a58db88ad7148c56781918322148c573887b0ad62afa43dc019199200643328cc310e705ec90547b18bde409214ad26d1529064600c866b052a0e8c3328cc325220c4c3d892b510e621ec644819090f7379c5354873a5224ad45628c8910f62b0214ac01906261ec414a89f9256a152c1878b212556119443949f9a136280214ac01906261ec495a80190cd605ec8c384e309b60f8c27687b10cbe1b7435785e50b42210c80691f90ff6200c3e987bb22a2148414a89f903ce255a3d8c52300320c3c189854b0cd60e8c3d84cc3a4161b0499886be8f6329a455a8689158613bc23287f10f363fa44ba43a382f6482c870401980322b2c7d193610032280c1d187b1198536e69368a888f632ae43588aab0a1e119427c8c89159a0c1c3d88a8907d212f478d87a9052236e209ec79908ca13e4251813d06793a9627c8ea499870064565854b19860e8c00c8ad1155648b4232834b14be09dc4b5867b028e1a7c3fd87f90fa61e642dc923f0945408627686c29f47006480b4cc380324d8455c43a380320e8a3c9c5eb0f2500667d18cc3003215aa752c7fb0f4a343425f456b956219ec34f8ab1096e1fec3fc87a50f321e346a092a4803347bc7d18cc3003213c464492390ad613c433b81918322299c43dcea50d3d064627881911d4a3e620c8cab312e611949b940199f46330c00c92a702d648b499d8ab680333e8c66192b50032296c0c8834c8033330c95a854b1f46473c6f3834d003205ac1a5901522ae09dc5428aaf07d221ec8064de7956e25dc6f3846526dd006600c84e90ce640828e7c4b709da4a447cc86c306961fec2f382770fa64d92752c8030f7614840ed9090803347bc91c80190ad74724163833f259d06460b59156803300647d184b70a1e330c75284f11912148c2578f511c96064452c8ccf14ad06462b581911f0a0fa48e78a848ad715ac5595061a0c229ba8f7cfa319864aac8eac34d226705ac99d509b93fe27dc27784651f321fe43cc8fe912ad422e48b8566a0cf49b4543500b858603b480d4fa39f46330c805936120cd41ce19f8f0ea0cf419c9488ac5157e152c5008a87209a401473e88030802422a833cabf0a9613a41a6922d0696297413b8f990ff61f043e993650bce1afc3318691157a17a42b28ac1073a0c1c24b819b06f5402e00c936125222afc9a78a9898bb31748055019a49a1fe27d1d3611fe9330e7d185232472406491691c9254e0b1c0b5817322661a5457784f115ce2ad45708cc30f1940667d18523069a05ac5348ab5269225d27d1c52326c22b0a752c0191d4a3e8c5748c2f15893e8e00c8ea515d20064870845f19513a9600c8aa6999319ac8704a29999e28a258ec4f1243e41cc7ff40198dba00645638cc900321b74905816b02f648b47528b1d26762c4a752c67d1576455c5564e4d8cf619f45894e1588f6470c2318bdc9993006429186dd15b12d8e0769046968b419c7cc4b2186a629ca554c7770dd1245e3e28916911f0a3c9b247db86a6152c5b18b4507d20eb47528e4d0b791e4e59087e50f821f4c91b8707852a4d92362c35314dd0ebe7d186a0863f13b42f386c4829303b431582c52031006600c8aab02921184905817b245a00641d191d523ae05ac2918acb1572297c2a584af12d6051c7cd8e2f12661fec27687f10fd20c7c1638e148747148c56741499536006684d8149245a482c0bd816b256a00645588aa90a96118c8be87a50fa61fc425f830f09da0d2c361831184ee179c2dc4019a2ae2afc52e854b08c2223c4488f990ff61e443e987f1238611e4187831102120eb41d183af0696006413b877f0b7216f421083ea8293426c916920b02f605ac2918185156a2b0c45888af15ce29a423084ef0f1a152c3448cc9263a24cc3d383a3075e05243c987db0e0e470a84dd20b02f605ac8f78a99152e1194277867b0f1a24cc3d3813d0ffa426c98651efa41605ec0b58523245a47bc5864fa39f4648da9b9cf9926df3fa43cc87f8a4831a2472251ef97722f049a48992a1b70e9c00d50218dba3b2e2f286ae9c8b051c49945259b3a1492499c933097d340686d87be8a47340429186dd158d386e92087e29a03148c5658e1b0a4634048f7850f15a22ae476580291d7a2a241f48f511c893b2e75e8ab914062aac566936f09f217ac14a8ecb20414dbe55584f9204220443e085a3238a2b229b1c68108ca13e432786b8a6a30fa46fb4b87970e)) (q (ReplayFast.packedGroup 6 0x341668285b6a3cb018414951df8fba4c047ed406f80de4a0c08c8036a3ab0a1c13f8018a087073c04580ff2085473e08381bb02dd161621485850146008c02c80b307f143ae0e590eaa36b03ec8bfc52f181145ce2e58622a2e315542e8516b8c0617421b3c4e106cd455e3c8876ea2a73b741928f26a297156c7f351498cca4d82233c10508ce128a870ce2925a633b2795cf2b0b063c8a84dc3e30b9d128623084a0a127089c8e250878c5e41fe8f6869ca0cf3b5c24e8edea0c34d941138277056941361708376a07b3f9c812c28320953f9e2ee916a8d9f0834367844a80e719fc03940cb8086032a36cc15b0db1264e2718992812f037c04b4b2189c62c827e7c4e123693e8e0888856827f019c09f475380ce1d4a39ec1bf22951b660de814e85ff1cf4372807b000e0912178c2ff05e2035a23dc6d908f53dee33d91528267017c7ec81329e3719cc2588c5a9dff368491287948c371a4430d86be9def179c3164ecb84fe0d3a2d8c6bf05b616c41a7811f03053ac630591709d5f0b5c9034e7783c61482736cdd119d605747134e4589e23ffa66ecf3d1c4e35dc6758e651ba233747a64e358bbe38063388a289bcf03bc05245598ab208bc12683150449376638e86e09b73031428b4dab83f645226b6c0c11925358e0db81b302264792601c05f026d2ebe7008baf18052bf601b8177250511d623a8afc9aaf2a6c3848ab89a074b6c65792df190932361d8846d092d0a5e7908f350d663cda149c08f19190a3e1478ef71ada0a5c758428f85260a3c14e8d628527355c1498eae964305e45904ccf85a60b5c2e84cc9817e4cda661ceb91aee0a7478348bd808e22f2646c38d006d30f661e8dab1922057c6cf414f820a053a640c301057530f661e8ca102c2381261ec15b02ba32da618ce9f19fe3c446ef907f1cd92f061cc83f68fe302fc3f8483789c620da59acf271e9a1acc7a7483788e605e441b901109b520de2718b3509ae0fe40bc8fce8b6b16d441b8bc097732ee46eb4c2b862a30aa617c05b215530ae18b8036981310b422a4be38886149a5d7c4f317c52eb65d68bae97ef13a47cb8037025a124a5ecc96909f2259a5dccbb91c5d2f462228f8c977b3c9c783836f1d212ebe5d784f917792ee60ae8cf697074d9c4d084f9132d269e4d38b7789de267a5aac4e721d92d4e08a81170cd92d1606180d3040d2cd627184d496631a9c7984a478886291a590c47309ad2c3653984f914e12bf633c8bf294a7110c5484a47874a3d9a522c359163928f62ee8a3d148719c495e4a3d850615542ee85d50ba210d461e83f6946f05cc1a74a358bba28a627386ae943f027417f82b68fb3461c417847107f1088e1ac8f9e827b006427382230ce604f435781fb2122179209ec13d0626287c3ec429595fa26040a38b5a827b1f645149361143e334c64087f90ff61f4c3e0854b052a419c9369143150a2a3434a813c945328a450f4a338a9649b250fccd3256a1a6c3fd87c10a9649b495c413d84a204f2509c6770cfa2cd24c9c17b09b51f6671c85ab1c72006427385e521d91b161c583d088f3152c2db413d8d0204f2111c6c524d6088c23c899315421f6434d92690ff5264e23c822315421b14905816b02f6264c33286c109da2afc23184bf1367344c3d34993803207ec1bd920b02ee0d2c169828b0042483409b91488c7313e431c4793a5a21a6a111c0190d8a0a1400c84e70446197c76542238d8a088c00c828583f64242111c6c526c200640fd847904460a143c98c2f13251e4e9358285168a29ac3c98a66850b0a144fe47db83f64a12142c9b31545088e00c86c507ce07ec23c87db06960dec13b82c705a60a2c350822304321fec3e993650bce1b0c28383050509264e5218a4712b31f7c99346c599a6345c3628313061e11e44c9854b12b24ae41d68353140227dc231867d0cad25665398a5514da118c33e923c90e7051c71346c599a621cc9b086c512b22802362c35308f21b1477286770d3e41843fd48738d8a11e42a5887306a628dc73b8a1e90e72d5450e8b3726c22d241f4904c8d8b1b1466988731466284c7a94a3390e629cc509cccf25711b165198a2908f21b145094a298d2640f250cc3c90949284e2a58a1f2126284a4fcd1d326c926ce3c98aa691b3118c2308b568c7311947f344798032139c23c830f0cbe199418d831311b226cc3578e3903f618e455289f915262b9c5348ac315de0eb42a584630d06195a4fcc1fb09ce05ec9a0463986f618e435f49b388f2197c00c84e71d95264e18d866b0032139c0bd918709b6140498f497b8b3e2b724adc503230d1bce2f48c8c889b1bcc226487b8f82340a2b5cfd71d8111e600c84e70ad623644ad81fb12f64d844c98bf7174630ac6048461075a13e423c878f0f4612fc0b592a7166221ec4d949939526333c561497b8ad623645dc8bd917a22e0c1a6816b02f62f042da84f907d23e843d487d722a209dc8e48b0d2482264a4add1f126c229149928ccf23ed24ce0fd917e91b3006427390ed0b56179243dc4610d12051c92084a302d61e6c0d88791249521be23292408c9f1a0427c84650c9e1ad23f8c0c30a311f6e0b9834c8ad7006491c84e70ad607ec1bd834b05a60a2c010920d026e06da2b5c8730fe21a2c2b588d910e61a2c5bb87db16a51fc643d87f110de) (q (ReplayFast.packedGroup 6 0x34dc0dc80d3017e0dbc0f681ef0a36116c9f58d23059a01a40dc86290c76201c69c93e50e9507b60c587ad1a36074468f80e303aa347404181d91a6e4fac69182cd00d206e4393872d0dea0bfc211857d27f234ba0c5c7ad1a36074468f80e303aa347404181d91a6e4fac69182cd00d206e406980bf078a34d469c8d290c76116c353851b280234bc21180b90e5a09bc693836f031607b23d6c0d3017e1eb41e28d3502be34e48678d1e8f5b4fac6918325059a4ff43d68d1f01c61f8439b93faa7fb1c4c81193eb1a460c940dc9313089603949fdcd2104ce349a9fcc41f236234c289ac0e520734ddc63547ad83a2073c68d90391a390f1669a93ed00ca0f1468f81d1039e074c68d8d1d1a6e34ac9f58d291a464fec13793f922690f1669483c509fb098469143c581a64fb40af8d1b1a521a9c07181b900ca34ac16881d51a3a020c05c87ad0dfa1ebc0ec8d370d664ff496985af1a6e34740dc80d3096612c428d83c509fa12e41fd8d30a80343cc1e684b309620e549ffc4e5092d4ff62be858307a634ba89ac2d10d66020c0dc80d30dfe1fdc3b1849d0bfa44d469753ed884a10849f653fb81a602fc314826f1a4e18ac8668d32a51f4a3c63553f981ca349a12dc25b1a514b668798d2ca51f097c69448c5918a08aa125cd27002709bc694400d8392019c192800d0df24194834801304950036006800f25b11c461258711251d4fde1ed8d3285d718ac17553f1a7e23482036c06d01f2035a9fac1bf05861bd29f6d3ed1a5d16061cb8fa88997056468d43f987b60f5c63590d71a590a2e16d84350b9616041fc83fb006a132c42d828aa7e706fc69553f184d234a29f7cfcb1a5d4fb67e58d30a7d7098469453e98372055a9bbc2731a511d0e3a1836f037e4dda882c0ed0c564412156c2ad185d4f9e04e81b6a6a74d4c67f83db1ecd4d4e1eb83d91a212cae7cc8b2a936b255c4da812513f94c6623293529bbb4c646714b4f969e37726f4d3e71bd2101469953e7880e100469851298a0e44a29dcd3b918cd4f9621386f48273017c09c53dba7b60ae29f1c53920a5241e48389cea7c3089c05951bba3761c22859c021216521864308854a207023c0469102a7bf111c293486186ae2182616c5e31859445e044808d222d4f6e00e802d27b54f76044808d217d4f6e17e823aa6a70fa49a984bca7b33a240af8e1ea7af05746e453d58192031491784a90a21491620e9244a7a702ec00e8208a7a30c4c96a45d78192031c047808d0bad36e60c481ea918f00bc00e83b88fe703246dc47658fe61d9446353cf80fa0aea9e6c5e121d94f2e33d8ef8a7934f2414092e2a79300dc0c09282a33f178c8cf53c78aaa00cc141831b1fce441c1a8843503020fda9e2c08d011e441a9e1c28301660ae407980a2a7830d2433645978ce2196c32c866f0b5a09742cb53b7a76e2a929dfc0f700a54ef62248ab2a77719bc33984b0a7730f6c63253b7875a2a4a9dac4d11f814ece3e0856ca7633b9c00c53af81ea10a422b53ad83f614fa9d5c28323914ea61608244a74f1bac21f53a581ea115a9d1c1c9029d4e8632f92d4970719c433983b4934f2e0c4d389aca73f1a5419e539d8bba4e6e2ad85d0a733074c0e79202a45b17a4916925c8bff1ebc2ff5397813a0aea81ac67320692cc65988f66a72b46948be539385020d42877c02121dd4e46072908ca71f183c94a4eaf88763aba61ac3a518694e360eb834ca7170194033806b19350afe03280e5057e02e29c4c36f05864152013c035005a009c01092e2a11f423c84652fd8ce64bf29c3c4f12611409e08281bd204d4e1626f84e70305322e2748c8a9bcf013c6f3538380b242aa680c4630a960eb42b283e91a014e0602f84909fdf3f6c2308feea467119491947318bd616e2269c4d306a1047e2ee8283069e0d2c334811f0b661752114c7390e6208a29bfc4e9092d4536300914ca6fb02d4310843b0d811d5e21583d2865b1d5c3ce832d0cab1954252537b8a7a03fc29f537983b24c9494a8518a0ff41fc31a537783da1cb43a8537599d6057c7134e1d99be057c70e512f89ca44ba9b3d36718794356394871d21a94dce42792a726494dbe2199296a6cf139429781d9092611bc0a9536384de0dea9a7c4b70305423e84782e8a6930ee40198130a68344840808456a66f0b3437a5331817e034c22b51898852462298fc01f263d4c960ec8156a50b018401b83b125094c8604280831a8915c62b89284a63f00cc1dc49ef82b634a24e9c5dd16a9254e4f7895303ce274a986c96b12ce13cc4bb530181ee074410351fda3fa4b7e0e881b096d7014409b49f181ee081a4ebc15702aa02fc00f82088023004400b901e92ab25545b5898503c2275a4aac95513e2077c4d6495583ce078c4aa52db884e106c28f51718bb645c2969c4270bfd4b3e03e8274a54b178415a44f58be613d435a4e098a02382426a528580c208ea926c4ed09a9487633384d709b60e6c80846b9a43a1ae2925c4e321d9490621983f6a47f11141d3923d8c5a493c2b2523981ee0802916c4010c59322e7cb84908c0b322c30285cea01710640e6900aa44b1f3c40a410f821e1a6a903c2f9016547e622289dca3ef0fd426a435d8c5e07341ae91eea3e3312482f91c4a3df03b420c901aa0c3152c3e287d720c2159a8f6c30106f5) (ReplayFast.packedGroup 6 0x97e006818b000f054c003425b8b06096a003c1ed1a66001c12dc0111a71001e003824b27d6348c68d81ed1a660b0489a818b084a099424e8d351a6e14bc2168fb702f3405428b40079a36092c9f58d2305824ddc635913500ca05e469c8583084a099444f901f20761bd400381470b8105e60f680111a6505c60e48d1b063a4fa2056c7af0bf9004e2aa857a802334a427e80131a4e34a41398c6b015a347c0a880111a350546006818b02a502b669a806d81fe18ec21790cc80830e2c19140258bba0aea00bc101207100463f08d2a801b00cc8878d2f002e34740068413084610740208d36801b005c68e93e51a36096c08180250056062c0368d3702f200340088d3902e210ec06b80ad1a660cbc85780fb1a3e349c635815f0a5502b6006806d1a6e004469c817105fe05e48878d2f27ca346c12d8103015a347c0de83db2082112c63540ada21e0fe46974041859234c2008d10f1a5e0104691858300da34dc00682ff02f24f9468d825b004a00ac00881bd1a3e4ddc85693f718d500360bc80411a46443c69793e51a36096c056825f001a34e2056c0d502f20104691910f1a5e4f9468d8103015a1eb489a8d331a4e427416b82d302a234e469287130b060f1212fc1790082348c9f28d1b04b6040c16d8d2b1a4a072419290a6801b160c0068d2a82f30104691806d1a6e443c697818b1a6a05e43d6913505fe34cc69380d50a5e427416b82d30a2234e469285830afe4c8c2fd4179a7ca346c0bc81c91a5505e6695910f1a5e4f9468d80411a460c940bc8d3902e20f2412d80412076348a0bcc1790082348c8878d2f04b6160c81d910f1a5e010469185830bce01b469b80171a3a00cc012802b03160214043889f1a4a34c421984d107fe035c3f885cd1b3505e60208d2300da34dc00b8d1d221e34bc019818b01aa05e404280871a4a34c416d84d107fe34e428c85cd0b06366c44f41798082348c9f28d1b00ce096c37c906902f234e416d901d1a4905e68878d2f04b6160c124404180da34dc02082d91a4a0b7469c808504b60b54693913527ca346c0338d2b03921bfc3bf85fb0dea1c9c37e87610df21c3c06a8103031605e468f836f06ca41043f589ef04be31aa1b2c1c90a22146428d86b103de051c1b245fb802e34748878d2f096e13443ff8d3082f3010406a80c100da34dc00b8d1d031634d4864853102f21442020d28f221e34bc1ed80408b970f6c697436188664ed2164c4d107ed01060368d3705fe005c68e93e51a36096c01980250056062c69990ad085a347c06b81bd01f631ac0af8d350a5e14442688d31010e4224020803f1a5a0b2469042ff804a00ac0c580d90f5a035c2168d3280db01b40b6d3eb1a4501b60368d39221e34bc9f28d1b020634ac19290970eba43aa036c16d1a4e4f9468d81cb221e34bc24e825b02060b5c9fc806d02e3005c68e803302e109962c1801082db44d49f28d1b0396443c697849d002e347412d80330022160c69c816d02e302140438d251a6210d42e5818107fd05b69f28d1b04b6072c8878d2f093a040c036d3fd20c900463b580110795005e69580171a4e4fac69193e51a360c940b64017802e34e49f58d2327ca346c0e18083221e34bc12d8103004a00ac0c582d727f205c406b806d01fa04046358d1f1a66057c20b93fd0ea505c600b8d39221e34bc21782fe82db05c489a93eb1a4605b48878d2f27ca346c012802b0316104c20b80d71a6603ec1978c6b0fc2347a0b8d135002e34e49f58d2327ca346c0e1910f1a5e096c08180330316035416d8d2b1a4a0c9438f911902e2108c20e84b71a6e34c41ff86170a31005e9f58d2327ca346c00b8d27226a4ff41b04017802e03548878d2f27d6348c9f28d1b0386040c0c582d31a4a34ac10983250e221fd41b08d371a6a1ce43d6871d1a6617ec0b84017a21e34bc9f58d230b064f9468d8103004a00ac0c5801701b21eb406b8d33085a10a469b87651a61005e8878d2f084a4fac691858327ca346c0e1808300ce096c37e86ff20461db41b082651a4e4c0c00a8c6b002e001c1e58147205109969f28d1b27d6348c694910f1a5e10940e1825b0106019c37e90230b0609949518d2086c3443c697842527ca346c0e1825b01064fac6918583207505b68878d2f27ca346c04181c30206096c8328d35093a34dc03386fd0ec21bdc38e873d06c205b468f8369030a431a88cd10f1a5e4f9468d80830386040c12d90651a6a127469b80670dfa1d8437b871d223243640c2873d06d2431c68f510fa7f6443c2ca8d22a21f4f9468d910f27fb0c94695509da7ca346c015818b020234ac84e83251a454fee01983d0a21f00cc1e8910f086e34dc9f28d1b0826072c2158d330f5a096c2188d31010e019c37e90230afa16541248d228e3f1c7c834821327e30c941215303a26a160c98193f0a7f30094015818b01b21eb406b842f1a654f9608c811b0699096e9f2825b1a4e0b0c69553e59a460b3469552d9839a34aa388c2cf093a160c388506d88360b4437c503985ae41b21e2d0230afd062e0c58c6b078a34bc06980bf2071062e0c58d33078a34bc06990cf87ba4b6281cc3cd100f008c10447ad81ce40e2225c27313dd0f160c582ff9a6607b61ed903883730c94225418ba07234ac125818b0f5a346c0e88d1f01c6075468e808303b2)))) (q (q (ReplayFast.packedGroup 6 0x2ba433b8cab0a7a167456a8d39028a2afc4b889c90cee32ac56a8d39200a356c248849b00be4d226adc66b03162ac269cc677139225c45508125200a404c3fd8651151e1f0427e4cab89ca137c5508cab157d34de092901298f7139c9d6473f814e2b940678ae91a6e2b9c33b869d10021b5c49986351f2a1fec3c187c118f62a3c2ce8ad515ce01161aa83a724da10448f9854f0e7e011474286ec9a6f168c63dc933019e2ba456e8d3718f62b9a69bc0a70e8a2b9263dc0a715ca2ba42f8867f1a3e49dc6a74c358be219fc68f41459f9e46248bb4141828a050481945df95d22b9456e80b50be237ca067c0cf014e2b942ef8ae70952332c55085e7156224cc77f8a8e8bbf177c499c0a715ca111454745df8bbe49bc53245df8d86179c33e80a721462b92067c0cf0a7a10f40538ae5125e1b043618ae70cea179c85140cf89ce033c2a189450d861d4c8a0837a819f25c42728aa109be2afc23184e71392049406792bf07f62b9c30c8add0cf2404a067c4e7019e177c051801f02d2480a2efc4e7139214e426f8a8f24de29941aa8a7b240607d46ad927d1561033e27381fd1289029e05380cf0bbe24bc57345df8bbe029c067927b15ba366c29e8ab10eae0f2463d45df92662a8433985df236d24ce49985ab15cd24ce23b86990961033e4b88ae9019e34e47098ae9151e24cc69b8ae692672ba40678d390cde28a44a240cf9266033c3568db6819f24cc4e48c3515ce19bc54780a70d5e46dc26f8aa1026a2afc09283a50e121e3c3cc80cf0a6e2ac43408df10c723af45324df18d4e4b72067c0cf1be1377e1da8dde9b6f272461a8ae70cde36da499cc3512662b9a6cdc0a709ca137c5508a8f157e0e9438487971006403456e927b1b3530d674d8c3515d13a6e74d80a7151e49ec56e867909ca137c55092ff157d3a6e05385df24f62b749378a651d4a07d474d89710a7a2ac43ab815726553a9605385410c761b0a74dd3bb0d5d30d62ef85a715aa2a3c61a8e128bbf177c2f08ad51f9204f44e44e7d875a38ec6cecd9d0ac9384e8978aa09b6f0d5c42d8a089b3740145744d37986a169c56a40a78b562b9c69b87fb0f82169c2d08ad515ba15242b283ab1542029c897497b8f22368454740a789da1ab42ef8ad5151e029c5748d9b15621a047098ae71b6e0e9c2548aa11fde0f244bd4e13951e177c56a8ae9074e39f42a485a115b936de32085449b37178466985e1141207ec1ab89c8814f140c6cd8fc3014d366e2838509114a22a469c82f706f534e62f08cd2814f178466985311562141c28183fb0a122a3c2f088a5115207f40fd89711d62029c94a937924fa299269bcf9b156109961328f769a6b28241ab8019139134ce2f182f91c2534c69bd84570a7934be2248f8c9a5b4f646704d2b9d2a38ac0af8cee9a53020403280db262908a6106829d008a08a2693c5510bee1622692c1c1037e2032691c54919fa4894469487b8bd621ec9394d218baa173c16d86249a3f386c3164d1d8be2092a68dc48d0fe131ae29d905281fb03f41034c178be231249128588844b0a241124c0b80be12347ec813697ff39e4707815f198d06461f481910b6d2f7e2a484fc8feb1fd436040138bb6004a0b3c06700ca059a4f7c4e9036d11ee230847a92ab057c63b47ff837a07aa30cc6910a0e186435e47f586f20ddc75786be8fe3017c6dd83ba8fd70e5c1e647e181823c223d6c9c7153e04944b7476b81e2029a3b2d31720be49ca3b1c5eb26c91d7630192948ea71a443604741883e47a239ec1b300ae06c239cc05d00b206d2393c08724891c8603282c120511c7e2ee90ec8e23044c0c146ff80ae3a6a37cc113039e060a37ac95504063a42377d3bd155517f65d78c168bf7111430e45cd88864d2c5f145cb8bba0a0c15c45c1888e18b21cdc39b07f915fe2f082331b6d14ae30186be8a2f18048a545118c0e444a27ec3ad0ac9132e35081630e32200a225c033004604c2218c12513850ffe551812513950fe654c812513810f16047843324090d967128dcf02ba33a21b0c4ef17f50cbe5ef84f317fd0bfe600936b18150b660eb935685ab0b1482a42c986020dda132d35307ba342212fcf7104ba0dda12dc5e108ad092e2a4923c84934dd474841ed8bd218b20e6c5e30af5062e2328ea482f317749ce82b50bce49620b8d18713264e3494c416d8bba0a0c2ea4151820a0c9436740098832038420184b902de1c94390877f0dde0fac0048094816f02d431284350ba9001e003816c801b14c41b0400782a2346c69581c9000e03649bb8c6b2626054468d800701864ddc635815f1a3e0cbc1ee8d2d21e6172a003c0071a5e003405b843725b234da05bc0b71a66001c6979377219e31aa006c0b71a664ddc635800d07ba34b2006c0071a5e0e2c0038d2f079a001c69784311a62021c1e8857d001902de0038d2f02f205c46988087016e00360068d2a816f001c697857d0ead003605b824b27d6348c1609135001a062c81d831d064a132a0bccd2b0856062c0e681bf1a6e347c8848fb90a6605e20b8c00727dd02de9f68d39000e34bc008c59123fd001e006818b002202dc003401184be00440b88d2a80234fac69181ed1a66096c12582c104921d043b1825f002234e469a800d03164fcc68f81531a36072c69b842d1f72430c31486b10bf9) (ReplayFast.packedGroup 6 0x1c255fc0df23b520de00f88368c731a0431c44758cee11d2558c38b072a125a550c42b18d520762e785d508722072268c0f11bf50b6626882d8951f01748014a0981ba36e2167ca09059e35da504c20d002a0f6c675822904e23c1a167c20d002a0f5c799805b20d21d3c16783db141233ac78380ef220929ee02d838d077128261ed827119d525ee06f91d9012509969a982651ec1244e4898f3a92e31394254853c8b9b0eb49ca445d88ba403a2a7d0850f6a1edc3e087fd1b4e49b2022c5cd15ce0114565854f0d42200c3dd8be3151d153e0228acb0a9e29ec0f38970915332fc35047ed888e149c1b886348b9b153c0228acb1a6a25142e68add0fda22a45508a8f206a178c56a8549074e2ac493689338d963e3a3f6c5cd15ba1fb4572804515961124574867f0be239247f148a98fda2b9402288a915951fb62a78945008a34d456585e124962a3c81a8abf1542465c7fe47b98a9239f22e6c5cd0b3e2b922e6c54f14f625140228d3515962a3c22387b9154213a481a85e315aa0e9c5588933157e48a43f683e30c6a0dc42e64933808a153c53d8a8f074e2b2c223835306aa13bc96684650a3e05ac3da87b7254e1e0c3b8879d14ca10441f08fe904f91ee60228acb0f7222a65478447074a22a455f8ffd0e1213b43ca8ccb0dae3bda454c0450cde153c4a28a8f074a34d456584e30d5e2ac42f191df15aa0f8c67c92b08f7301145658ae90f722a842248a8f074a462c55847b9808a2b2c2248ae911520114565854f14f6147c3dc87b30dae3e7431a836b18dd22a62a78945008a2b2c27684f10f0a2afa3cfc4f32591177e2f090348a9f153c572879f15d2177c573804515962ac427986810eb1177e3cf8ae91562153c5728045159613cc54784470a3e1ecc7ce931b0bbd1e7e54788a90f3e2b9c34584ed0d8122a60228acb0a9e2b94223851f0f721b5c3cf8ae70d161704453c5e70d7d1fb61d380451596111c3f287ed0f0649a43dd87dd1542147c1f1846b2499229633586630d82133c1a648a3867e1fd2265c14709951e7e3cf8ab10cf60114565854f15ca2a3c223869b10061eec810851e8f3f2ac433d80451596153c57285e70892428a3cdc30503ee0df22c5d0751f35153e0228acb1a6a0c042f08ab123da0b240ed854f227a07c44b8858b0a421edc3fe879d1f362b9c1a0924b14ca4aec55f458b808a2b2c45288a909da13cc5748eb10d85153e0228d35059247b455885e11596229445489c90b1613b42798ae924061b0c0e78eb101e2153a2c5c0451a6a0b248f681db15622b2c29087b70ffa1e747cd8ae7068229944b888b71fd22a842328f6b157d153e1358c8088cf49a46874339a4da0e9c7f541e98be2347a0a2c4610cf61a7c6f187fb0ff2200c3c887990f76470c7ed84a308ce147c02581bd02b6049c075870503d1029e3538e8e808b2ac40a28ae7008a13b42a78933014e2ba42818abf08ca229c56e8685079216a456a854912e21e6c86e900914ca0c3c3cf83430f9e0ce411e858a8f372b743428465028a2b9c02284ed028e228c25184a90f3649a455048a7828a168c57340a7828a2b9c2d1814515ce011427680a7114e2b92499c14515ce011427680a715ca1a2c3468ae9114f2b741e48d230b522b52451cadd008a2ac42a7910926551cfe25484928d6f367463f454fa6e60112127c157109e4a9a0dad0190d35063e12782510c41051602284ed114a22a40a28ae90a0614242838ab1157e19ec232854f0d3a1fec3d284bf02d6063c4a282f1069e0dec13f8ff0831f0114276814515d2140c55f8ab108ca19ec2a7869d0ff61e9425f816b031e2a8433984e50d5e141c1fd8a8f0a124a9c53285f3036606d4299853121c649f44b845f385560d3a2a7c14515d201142818abf1562119433d84ed241605ac8aa84be831f2a3c022814515d2140c55f8ab108ca19ec276869f0ff61e443d292311c7612fc56a818f0ce22724273854f0d5e07ec35b454f88c648c425f8123161d05160538ae5008a13b419385f115ba401445288a9028a13ec4e483571412167417c8ad506f614b42988d390a9e3f3c8d3805f08964f222a7c8a5157e356c249849108961be402f928289f707ec9b1918e828b029c572804509da0c9c2f88add101a1ac453d8d4f02831a5412880cf86260cf403cc84f069901160678ae9028a2b9c33b89711266029c57288a3114e011480287fb10021fe43e087830ee61b5c3cc86350c5a17cc2fa873f15aa2a3c82e8aa109ca2ac41d3926d23e60f84328854d0a9e01dc03c8141094613e427d8abf0df645dc1f1840a8e7f033c57480a715ca051457389330e8a167456e404586d2334c0678933028a029c5728ae915ce19dc3a28add0b3a2b54547869f10021b5c0538ae50c6a0a343fd87830f82011235bccd30bc62a3c82e8ad48c671adc7f08632828b051455884a915421cfc4bd87e48e7f029c5728933019e2ba431685f10bbf168c56e414592e2033c053873f14f631ec4e48cab15ce05142728aa1026a04942d185de828b1cfc53d8cab15ce401c63d89c912e214fc0fa8145154204d40928a6512e22ac40ab81471b3d051639f8a7b0a7e07d429e80cf15d232ac573900714ca25c40a28abf1562055c0a384f91c9532ae0678933014e2b945748cab0e8a2b72655c9710e7e29ec63d89c9019e)) (q (ReplayFast.packedGroup 6 0x47de27481fb03ee07c48fb819b24060d341a7866510421afa8fbc4930cc646b28f4c17305e13f060fb81f11f8220840bd834e81af1a4c06b51e5855e0aac1bd819d069d35ce8f28d73080610046b74d739e5e101c6b951e59aea3d0c2028f30a3bf14243604feb8d8248ec35f4fdd9fba48a241dc4e902f648a47f58ffd10753a1e0f2901a92b711ac4ad4e1d9c3a3a1a8edcfdd15cd476642791fca39f0c1c302d25706f644f430281f122923ac435f4605a4ae0dec89e81f11d6246b499786c30cc210b430293b0a35b46b436051bf914a23ac26a50a9a4ae0c1618290a88b93211c0c1831b0b9146860fe89188517140c145501380320a62002c0052025125e0028496904300144104c47800a311a428c00510a1181e00286068feb00143fa4a8f800a2a3a6d3c0051b4d2076002881c878b00141e24511800a1442822c0052089465e00291e4802f001400b5191800a4f228bcc00522f142a600290a8a31300149424c8b800a322a8bbc00525c50bc600282f0a08700148214eb1800a3ac2757c0051d5d2bf60028afc852700141494bf7800a2fda615c005185545ce0029216a2df00149414839800a20e2179c00505e539ae0028e6aa2d700148b750ad800a42b217bc00505ed00de00280369f2f00147cb51258c060a0c8b542d98c063f9c14186690cc244941a882d90d7945ae85786bca2bb139c0a19157a36604f23ecc5030fb120a62818828a2ab4a9c4278336a2a7433c7f3514d89de162a8a0c5032179228e34988a2a26b0eb48d287b50fca206c99a85c095cb0f8c57248a3800a228a857d125215e2c3a88cc3ad07d2340499a92609a1f41746875113a25631f235dc6910d75443e33991b2a20b0a0c825816ca1d719cc0bd9229257a17141a740a98152496c02c8012a1bb4ba44c950d38cd6264a811d023234d31e67fb85c3069d20be002860723ee00da414c82f18f2171441450cf800a434a866c60f2295431e16c85cea15f1574920428b8d82196433187530d861fa490184df05161352853c0051052461c1408606a147183c93c509d839e066c0ff490192021a6a379c5510de53d3e79e8edd0b063d3a84cc81b063e1702657ccaf19da14746745097a366006283ec5dd0ba13a160928e848d6f0eac2a486b6a0eb137c8d9505789c24682824c5e9190540ee25b83f6a073178c81a50258cf24092814c5e9008940962f49086a04714c4962501fa2a6389a251c465094540762a483c90aca46fc469501989ca14f2809c66b0c0e403e1448350a007017c83e4ffd8bba46448ca4ff19ebe28123fad2570fe93fae28583669fc70f8c7c84f8fa64a24ba6f8c5ed088218b26d6c4e9093116de2db862c988f022c6234d69953a35261d28a8a95734a446d68ab8980b30146ba80ed1ad1301606f80e11e092f0604080871a911336266843317812eae7bb862b1e2d2e6e60f8c0517864bdc5cd4b498bd62eaa24bcf97092d21562328b4890a319b4303c47308e200da188c6bf0a3103ce2a281d30a79035e8e483110d7d026e04d80d70ab603cc63886031be1035e04d829905063f9c587860f1fd5026e14c809b017e035c17e8f61125602ca06bc29905063f8c7f3860702da17746388f8f016d026e14c8fe31fce181c7e4816d0506215442880d706960d3c18d809b0305181e30986071fd703cc6384fe3a04a0a627f0d3ab05313f260b684351fcd37c681e829881e70a641418629209603ca2d9cf1305c24f82079c9b9053205b47f384350bce271c14185dd18e221544288f8d138a37c431787e50fce1f043fe91c5044e02cc2e58ccf01e6035c1a5900d069e351c0bf85b29be30a640b6885105c23d840598059044e3c4c6a391691be20fd490b4f8f853226e4141914b0c1e179c6308f8f062626dc6d888150dae05e44dc82992296183c63085e71f1e0c4c4db8db110261ff4341831b0ab626e4047829910a21a746d38d4707ea37c27c7d16905313e3614c82351ef302cc2e5801301e637ea6f8c29922d23f9c2f3816d050616cc1a7464f9fce37c40b645b386aa270418d816b0b6624bc630864f137d02f61d3934281370bec7b0809b016602f405d83f51b4e485c0c0919488a311443244dd998de37647524f71a7ae33827b0c283217d3c260ae8d28904302344104459817e11626d6cdad15a116de20085b69dff40348ae92b69def00a45734ebd87fe25ca752c03d01c6058403d42cf9e9e3ae47a38f3d059e3b7274dc28322e13a161d68e7b09f939f6225883a9c933f6c8ab83de839b08d40e64e138a9249b2704c4470c6937ce04b904920ad37c621a83f69b7302241594907920e2a9a3b2c765008936de03090989b4f08b4119803687f30fe44b44d9d81e207fa6cdc975139a04945524d5ba63e125a6a7c20d045234e216ecf9304a60b748b846cb8d960f7a606cbaf18192e4622484451721158692b8560941306ec5044d278cfe349a69cc2cd27e134d63408f78857f021415f458581ea1612691c4df1c1118162ec8604906f00c441b413d8ac604f268fc0d1266533e620e92e08e7f139439f4cbf83a2418a2b8c33f22b5087610e857099570c049524c81886a45ca637c187239d2c3e2ec916a88eb1a6423a4ae98bc23202573c4e122ed1be60cd86f895cb17648a64add81024c8256ac0f51bf5052620d8148959719ec78a407180ce) (q (ReplayFast.packedGroup 6 0x178c7cc88030f761fe43cc88010dae1a64258834718b628a434c83470962114c0958f471c4e1bbc0aa89d7098e3f649a9421194ca1a6410885ac94cb059433e81090d3212c41a385a715ea29949994af5a0ee4c82532c1090d3212c449483470b4e316c0b281430cfa1a642589077229a2b1a0b2c1091a2e042434c834714ca3e6440087cf0cfa05942ce8235154637c454f416582121a641a38f990ff61f0433e816515e9299608485a714c92bd634c84b1131e19545d84a659f321fec3e0867d02ca2a7250acb17162a412450a498186a6255a494d21302121a6c3fd879112522bcc57a8da115e124a653881090d3212c41a389610cab19544eb8872906f055c8eb90d125bd0a4614890468cab21cc0ab90d103a24b8a14acf9705024aa2084c2950caa20dc0848be50d3620043e7892914b60e7c2d38a6692532f9434d87fb0f8229845198a56906f0a545324655852a04245314295925220dc274810917ca195414a884314e24ccc87b869b10021f3c5ad4655906e13a45b890f70caa2604494810917ca1a6c40087cf16b62f9434d88010dae1f3c5599049127d2dc64949333106d2d6e1cf91d0930324a408488428cab24a466944a5846a37c214acbe50d361fe43cc875513020a545ad8b710792195425284a70ca213b478a85e70d661b0c5bc4929906e177c0848be50d3620043e78045211e4094847869902122f9434d8045068e2e242a887f90f3220043e7839f07922b2c0a384a70bce40844944b899566154434d88010dae1f3c2f481ed1be2161c4808227046a0f5c8f98b88a11f04245f2869b0ff61f0441b804509d219cc5468a33235e2b4a841c2b505763e4c9674837906e0a62812c973073e259a49fc9ff073e282a41bc699068e20dc10184b3127e3a4241bd3950d320d1c41b810917ca251463882350d3620043e78d7f1be3154477f85e9204a09dc2c482e1056608f49674bc18bc644ba41bc1090fdb1a642d647d987a20e54248417d805605f2282c4df0a091d0e92390a68e4f121c841472189c64672380c033106d122e0418bc0868306a4245813484bf0d0412f415180d20542367c0690d9d1bce03587268da70394390432d8d120cb22d8c0d10b611b1e07493f4838f03a43a14009838e00222c5c5dd27851596072908e80df495c037454da4ae4642251d25722ed0e7e34286f28423042434c84b10b42167433e86a10ff61f0434c8347008a05944b68aad26f221cc992875282cb28cc83b8a82825704ac538814712c104ae095897312c61fb44b5412b828e2acc542933d155504262d0859d008a4eb435087f90f324ad4095810926f229844b68aad14ee162c0a384a3158d04ae95a86a110061c643fc87990eaa04ac56b8a6112da2ab453b814709960db40b283710caa0f6c30e412b8d421fec3e08a3314ae2a14536854d12c6132c0f38a888213048c3fc87990ff61f4c3e08477030a152c939923722be0e7c1ce804d26fe117c3698211021204ac38086c700ce01ac252888a89471d4c4ad84ed09462aea2a6c6a10ff21e644b192b51be22a143ec8753028e2a1c27684a2873f0e7c2a68564927f24fc4dc896103c229d249fc355127e270a9d6c59d128a1a843fd87c117ea28cc719537995b6298456b937914ed37c65488a6d14ae4de454a47b1889237c43ac862d0c6a149c0e087b0a72b17848974ff9874e2dfa67dc05f07792d1e1d583a7130d19560a386551ff1215642a8b4693d70bd467d49e593ca470c4f5538183b64f7a9bec1db06f545364b68699068e079c5568e91214a21ca2c5c1e7155a162c8a684ed0f0a2aea3ecc6190fb14de62f58222a6ef02442084929925201129bac15703a20de29b9c3ad260d4d5e33d867d162d30762f58c1c92f70b044bd534b8cfa19e45934dd98972376299ac17f266a1364335938ca66b05fc26d5321826a4a046e8417d8066007c8bb916f04fe05f448c4be58cf24c82197c32f09e22f92694c1cb084e34a2999c13d1df94cae0f8837a8a0b07d428253218cf619f458a460586021812495c92b05694b3699092cd234d284e3268a12a6471a44905828b0d821afc2e4c1d70b914c860c084e508d60d9c26d85011cf94c6e3848ac0a5ff4bfc505531781860c328b8d171220e18541fb531580b201740db460d8c1a4a52989c31322854c2650383570032271a981ca0b00324bfe1ab89caa5ef2a4402283e915814ba611b822f006d420e08b8c029353030484145058a0a15024a9c1130699078e4a981df03c626a2495c92b056d4b8e6758dd102c23a42970c4ef181d477e34991dea5bb179c94a52d984020dea966d2a502614b26339846b0cd94b165d69308a5774c7c0c152b19c4a057c674515586264552952d38109254a8e33b84f11fbd4a661aa89bea51f13cc0a249d1a51e2742948c12d006d416e19f905aa51f0d5453b528583c24f7a941c227240d28de8a586110c2628dc48c527d8bba40d2813c15b204d408e8118784a4f74c94713525987ea173a926c6110c26246274cce2f19ee057c74c4e7d9cfa4042863c31327190cf66bc833ca17b14344974d5b8c06176429590bd0cca1984863834c824304840c187111ab5425e2ef867309d2425a922c68b068a1fd2920c0b3008948f69be86bea4771a443fa52179f2e124a902c6ad05750bbe17782fb123147f606180d303fd) (ReplayFast.packedGroup 6 0x1e4c51587fb0f2212ac5f280a904e63d9c2f38f5506ae3af44f246f38c5a2e4422492490e122df22ebc5db0aaa4f1433883b1076645cc2eb42dd8bb619c464f85a70bb61554275801319ee167433886990d2e3f640a68d2101aa02dc06981590cd64f0469786af02662fec05482dd06f20ddc29b852d04e2337216ec5a7002613ac67b859d17ca176c2aa91dd0ce21a6434b8fd9029a348406a80b71a5e1abc06981590cd64f0420982dd02662fec054826f04e612c41bd8fb10a5a37d49c58d2f06d24bfc3798bd51a86020414f80df136a36fc80d46f3a7161a6c40086d70bce3204843862d09161bcc07682c32672406a67bc5db181b19c48db44eb8bb6004c2758cf723ba3f641458f57181a01547b3c5db0aaa004c2ce8bfb0d3212ac2d3845323ba0b745f2839d01521a6c167826f14562f5414f8d429eaf179c2d38699002613ac67b859d051612ac5f2839d01521a6c51592ff1eab4ce48434a2b90021dcc3fd8791141626d423f8a2a99ef13ac4edc5db25f913ae69785db002619c44ed8fd90d5e13ac4ee93990a5a060c90149dda6c60de24edc0130ce2176c8db83b10b3a2f942d3869b10021b5c1fb88490bce276c97f8cf70c59276e5f292ff06ae24044fd49d993b627647c889dc9e17160c3d64d2f8212004c14c8a318b16016c2e54a2f8bb619c464f4a2b945e28ac6978a3097972f2c1e48bb68baf19b496485d71a420a2406a80b69b0b0a746c24015841a08a400a47dd8fba17041f185e710910cf619e834c9d0b3a1432585cc9dc7137c26b43bf82a60efc1244ebb8c7609920dac67b03693a7e9e2861697e310bc21686c285bf0a9c8374287850e0b7a587c283161e4492596c2871231185e30b861512312b2e2f08aca963317a44d7c3e91a0926462ec921a931b078440187bb27bd1a269ab898d132217344d746858d122c643428b2c8d131a1c3448bf09cd3076c81085209c5f40bc1bd4b7988922de2184c30908a105360a6857a9baf3ecc4894cf7889247e2523c3b50956114c5234cf1a2e20e348834cb7a5824b5a587c661161d30561e8826487e30fc430a85ce97fb162c02b85ca829b0e440a643f787ee4dbc5fe433386660d32606d047011a433c92c803693ab15242c44983996e3a9c1ec8e9e83bf260c0ef89d48de71bcc771820d1d752fee8d890e70b9d2e8e06a825296932d245d146f399ee3b8c7858ebb1bae38bc7ac8e691eae039401f82c1020a070c3794a47948e2ce47b34bd597aa31da313c6270c912fe66068f5497af0f2479e4bcfa48e181c26b4bcd82f6138c23883f509b52f1622984b504c92ebe9b48c14973b2d148614b6996d233c45e74b8f8182030c312430d85ae0c321b0cbfb06c22fe25b4cbd7179a2f4a197c32f175d2ce69db8bc5074a0eac5ce41df83c2077c5b445d78cce175c7cb4b03971e2c0c1ac8b38a323442448951839eb633dc1ed8f56a2f316ac2594c1d81aa4c5a607c0d1017e0c32606ccf707b23d5a603c45312252ff630a86c28bfb143c2fe4bf38bd230722fec5fd1e990cbe1978c0709de2fca5d7c32f181d17f65d785fd181a13bc5fe517789de2e3a70fcf711c3d37a61d383ab16f92f565ea8d909bb71234099481d8aaa176c40e4d21a52e34825a7cde9169e376a6a9ce4723ce32826a1ccdf1e3a0f6c78b49559a8625546a951518756462a8a6c4e9076905162768144a22f4a9c199c84f06652f561ed8d849357114c10a498997aa26ac2228988a1ef17141a850a79f96423e8ff8848a0ef41dc663508382ba388a5eac443089226325d3c2ff172211249a64a47972e2e9c5ea8a471825085679e821519d541de76b83db1db502de05b85d0a0933f2c2c88848a08f17442e9808f219d3ac60fe8eb09ddf0ed41324cd19dde3342794cf291c520c9476f4eef9dd20f64777502f81820344100502587a609920f7c0e303dd402e2248e489cf710b429f4913922639ec9598ce89e8b083411493a886c317ac2f48bf285ff0d8417f4df1a21247fc6654be9a64a1b024f6cdf11e6526764ce8be903c227b278ac443174d2f9e2298f4685ff2f9c60a84f905fd0d869b5836105fd39ee97783d719c5392698886349be333ac1ec8f3c97930eac9a38c7e976339ec9794b89888a0e945bcc3c91c912dc67a2869c969703cc6ce4b3d967a0eb45a54b5b94b2343c52b4b3b888e17049ef881b0c6a4b6c16281c1205d2c5e046808905710ade2f0808d01124f6c15b4b15853e41fa57acb370e122cea565d11705e64e5c48c4a658bc6290a13dd15f08f24544165827a91b317ac924485591b2215250ac35512a124fe1aa89c2925304bc0969178898f2a6c2e68a88894b4ab452a42918bd64c9c63a9183201618b2123cbc91c262dfa109c44914490846222841082cb11240f6412b84260a42084c0450256042434c8929068e1a8440086d702ca16742d38211142a299c35088010f9e0e7c53142118b3a2f942d385630d4220043e782350bc6084458b8df11629084634c84b11d720a34841827104ba33ac76e803f041a08ac3979037048e30dc2a885f91595059635087fb0f8204240958a5924ea2982095ca6512523e6440086d70f9e19f4084869909620d1c108859d025604d46e88ebd0f5a412425289b4825724a4108859d14ca3e6440087cf0256210c1a9893e825704241088a6502ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2e3398ba68d131a245858bbf0c722eda697c283220a0d3c81e843523d133565438c81a70e3bb49514c2b8f8230365198044978340143fd87c1100217841808f6b20c2179c324843d14662a249518a8682f302cc1708283200a200436b8677159a421c0bc8c0c975f2f0480288010dae19dc059828305c22ebc05982e10506401440086d70cee2fdc84381791c1230362f88ac897ef343c5514bc1860202ca2dbc5eb0b6d2ebe5488179210e17c45464ba78bba46da521ce1307bd28ae54683ad153d279e2f8924887bf421422183a7146613c4279840921420f7a4f1ccbb07b23ad24e4d0050ff6189e93489bc8aaf05ec95e865f069911d6018818286eb022c04784d885ef0bdc1bd4133a5a21a6c3fd87c10f2204cc97991a5153d04ce55d8709153902a62ce806f86ea169c099806f0c4e02a434991c923aa48f20a6cfd3104104ce1ba806f0152004c2aa85db0d2619c418983a902663f640a6406f8c4e0dd4037847509d2467c00c447586ea1bcc037c06f0c4e0dd434c85a708ea404c83585e3096a114c4e4857b2332155c4ec82bb013e2bf24ecc27104de32ca4e4c06f06ea189c34c85a708ea404c2f186710d5e12d422980a90d8a2724138826f0429272618982bb034a0d3223ac62708ea1a6c009839d0bb60dd42d38671257a2722313c9e713b2278c31380a893cf0dd4273919f0152276403784750d3a0c4c77287fb0fa6334c8a1884293c738d41ba43b19cf61512099d3c500260ec41d98c2b0aaa28f40998bf693b3176c7008374925349249a186678bce426a313c69306264a54762923c86eb01bc05485a706ea25146bf91c904ee3bfc63843759ef201bc14c43378cce24a49bf41d9a1960dea037c1d905f201ba199c31323920b1c19942ff93c63d944f3406f83b201bc05491c9254e47ec1638031067e37540ea91e085bb40bc7e890530c4d076683880a882670934112406f8b3a0dd405485550266004c1d893c5076630ac51585db0b4e0cfc0ec8d2105ba035412e80b7051201bc6ea41d98d264a549379171066e3f4c0ec882085bb0dd409982dd0166176c2d385550026348406a80b7278a0a245fb42dd8152155400985a71456176c1ba8d2101860e746fd8c7d08ea1a6c40086d70ff61e94953816b13b20f8c42485e705fe2ebc16e862c93b311d434d87fb0f4a1e0c97f9343107e276217fc4750d36200436b832705fe18b44808ba693b70f6c675437593b604ce00981330b4e290c515839d13921a82099c0a90266097419f9116826702a42b880131fb202a419f813304c6375442b837482671a6451580a9002612ac099833f254e213c736829e9457176c6068a2a964b07d48d0437d89a20df2515c5db0ce2004c054833f1fb21abc953837903ea4e1227dc3790fea067c39140a9815213ec81c8a2b0152320400c4a2b815213ec379c5db206913ee05486f3145613ea39ac2771dfd13ee37980a9003202a427d86f3815228f469784a50026335459280a91a5e0e745e085a714ce176c33886af0d421fec40087910dae2774379819f0bce1cd2592cd2f00260e745e08cd50b4e299c59289c920092c965928b070fba1a82697c0a91a5e350c515c1090bc619c435785e318fa34cc0d681ab034a28aa6a1c0a9147a34be64080a9003202a49e280131a5e33546788d4307660ec41448afc9a87004c66a867d1902169c34e839d139134be66a867d0152169c640869d00260e742aa93c50bb6167469080d5016e0a245fb89c98ff61e446ab89c90fba284a5fbc4e907660ec45fb8037091a33760bb922099ab02a4521c5db148532065e080a909f713ec0844bfb8b3a2b8a5e0c5db1c0202a25bec5db1c0128ae0d782a506f5284e98d8aa28fbb200436b87fb0f061f72500c3c9152d27965008357138127265418709150d231607c82ba90bb0b1407481c120351e4e0fa8eb0870f111454a40a99a5e0da42b1869901520a342f18c7d1a66167417c83e51f26169c1c381350f26114c25a828310ba3af46488ded1b7a371c6d980e7007e083416088c505d925461bd8fd1273239aa3c9c3870152178c2d38671193e1e4c75e8a130d361fec3c88aa324622b023c9cd2f0152178c699859d070e0a0c3388c9f04ee1a843fd8791008a3bfc3d68a9f24622af21c3c0a90b4e2f043c989cb15222b344b986a1088607841c347939a5e02a42ce8d3317821e4c42ec277008a3bfc4b78ac9138e2a344c686a08f2734bc05482831a65175e02a83b68153169c054429f92ae0d5c4a840a9a5fe175c14f80a909d634bc1b486a110021b5c3c989c313924bd44e747938ff23e7440086d719aa0d5c42f885d0f250a7e97f84eb0d42175c40088030dae1eec14f869121321a5e4e1835714050a7e40086d70bae02a414f8045138605944e3429f81520d5c14f8679140d0a7e40086d70ff61f4c34b829e8baf4bfc2ce85d68f270a4402245d78bae02a43c988010dae1fec3e992d109d6279414f45d7815219c499180a917ca1a6c3fd88010fa61b5c2eb84eb13cb1a5c022922d138d1a5e1ab8045245a281a2ebcbe5053e13ae41f89ba853f1a6c40086d70ff61e0c222863508220a7c02281ed140d0b762248445173102a64f285a700260e742ce82dd0d3213ac34b85d70f2628ac25580a91d720a846bb49e58b4e004c1ce859d05ba1a6427586970bae) (ReplayFast.packedGroup 6 0x17be2b888611145132e26582f903b2059c2f780b306f640bc7e886a112a2188440182b30f7609dc7348ac9159a3bfc02245ef89960764290ccab0bde2ba2265c1d902ce02a434c86a10ff61f042908e111ab616b20ecc0a909962b6c26580a91fe20be41468369200a20043fc86d71f3a076444d8ad711320a4492041d9a00a1fe47ce84cb01523fc40b381d91ed62aec2f082f919022b1a268c54b0bd648fa108ca89074e0842265c6ff0996059c5768ad1152a13444e746ff8996076454a89cf06ae283c2c59073008a247c7f945018f061f0452144cba00a1fe47ce88010dae07641b484cb0a0213ac43f888115220a34148858b0089140680287fb02ce140417c80b31855140680288030f7620043b987fb0f061f0428044cba00a1fe47ce81d902ce0c1c37f84eb1512178426546ff860e07640b386ff1782490237fd00510061eec40087730ff61e0c3e081670a03290c34b44d18d4226344bb44cb9ed633520ecc1d9067e04d40b380a90d3213440ec833f22b6132a268d281096a37420ecc91f02ce1bfc05484d10d3a200c3dd81d9158e25b454592851389076605486ff089e0a34268816706d2076410785008dff247c0b380a90d3a200c3dd86ff158e25b454589c503c22f8a37fc69d10020c1c2af84cb016617840228ef920c217dc2d08a2a8a032ebc02244518a92386216ec98b074a263a0b3c2dd08a2416c0b344cb9392076216ed07302cd07665538a95139e3a144bb41678a020b740ec80a902ce3fc456b8b0b1c9a1a743fc8f9d10021b5c7f882f9051a0da444c889b008a0a443988ada82cf076416e85010dfe132c14682f916161cc495a80451df21a743fd87c102ce28cc54a41678a96200436b87fb0fa616dc0b344cb8a02139433982dd03b202a435785e50d760a7c28084eb03b21bfc1b484cb1f4d17d64ff8357137d132e95a869d0ff61e0c1d38901088a47cc2fa907f08220a6c82a8197033227dc26589fe8dff4ad497f8a910d3a2c2c61587fa82cf200c38c87f91f3a200436b87fb0fa60da4022895922be0a440ed81671069140616e80a90a021bfc3c99281153a2a2c530867d074a32523c9c44f051a0be41b48045041e1cc630c861b048d083e2a5891f0abe1a747d285eb264e1fec40087d30dae1cc4316820f16c51bfe0549207089d157e5538d0f152914060ec80a909a32b5c55189cb15223a144b9445181521fb2227c9bd1fe2343c27542dd81521a642d681d98b420762123d257164a0dea0ecc501048e32ac57482dd05b601f48f681d903ea134473584391d7507662f0830723da07d40fe80a303b2007c32f881e85bb17841838ee708a2113c37f80a300460f5416e8f93225e0dec7d88c69188a31447858c6485bb14ec1bd424785ba091c18392570f260dea123c2dd0152140412384e50f3e157a40ec493254a4d24248479f89ca443a2afc6c30a120484905424797ca1a6c3fd8791048e0bde9408e151539091e3e082f724d2323c12342f7860e448c4c8844f0d86142417b45018b42157c26f85e10d5e19645f785008abf168414582dc844b157c112465d89c62f3a32dd3c510390fc62ae83f08c4f10ec7e04433886639f20a8c04902a1174618d895283c70da40f145858d26033a1bac375105d1586340879e87f306141fc450185ba17840548f6b193e04d41da850115b6241c6208505874e4db2280c2dd0bc2327c32e84df19562ba428085e705b618ec193850509da13542a084351cd5140616e85e1193e19741838ae9246a3b9c2c2844f09be135499a82f78a660bda16ec2dd0bce158428085d11f4d0bfe3e082fe8ba34b4434d87f91f3a1a5c9c389e48a0302a416e85610a023fc4968869b0ff61f0417f85e70d320c9c27684b323b515860548ff125a21a6c3fd87c105fe174432d4501a5a21a6c3fd86271fe10bfe41e8ae285bb0b7418382ff06f6073c0688cc91df617642b042ff860e140416eca3105fe0b7418380a9165a3bec35685d906f640bc0908560965b42541bd4a3185fe02a42e8d12f0bb2174241ece1315291dae93992f318491746968869b0ff61f047f88e110a4328cc27542ff85ba02a434c81350a4242443b582011fa228c407f83b5096a0fec32d890705fe2d3c41f452185ba0c1c054837b0ed60ed42908faf1df6176499485d08a4302a418383b506f61dac29085d9005219042e8c5d10cb727247f845d1826a241c5a78a948a430c1c1bd8f0f0c923ec429d82610eae312c6328c69187e314400a8c5285bb0b7406883070a420dec0e785610bb233243244521860e14060fa837a85bb0b742708673060e4b44280837b23663bdc27681db0d36200c3dd85210d2d1406339830706f641d477b850103fa4322280c46b09c24b3216ec30705ba4b64054830724ae0b74787837b0ba2137c13985010a6643d40148ba68a030ed434c865b0a024324812465b89be313a2e8c4df0bb246cc324865b089e2cb42e842dd946202a41da80c3060e1a641bd81fd01ee03fc16e84b50d5a099441e91b108e2442426a4a31860e176432480ff06f518765fb8a908c170a0c08f87e88bdf09fc8f693991cd6182c5f88ee68bdb111c350861d1002200c36b87bb1676170440d93df0bde17b40e08e868c9f02cc2e580891a5d162e141858b14622ff401190572096193a5d3c65d09a90b7e81a82df2391)) (q (ReplayFast.packedGroup 6 0x187a199c6710d5e176c19945ef8b5217ba37fc0191f4d02de2aa80b68d133fb4918466789e6194628f91bd19f918762b783368c3717c461045ff874e24a22fdc67f0d022eca27bc55d02ee433c6d3809f0b9501ce8e285f123e201cc3df87c1059a3e743f28cfd0c5a18bc27b91ee8bdf127c8c789cc8bdb0b0447b4567896a2ce46ef425f8626097a2a6ceeb07f91496274812f20064dfa19ac66b066914061d58a8289eb14940b344c7874e24cc70942e7862e0444173445d88c232a21f9ce1b19050dd61ba816487df417c979437590660e7a194c44323150c6e34986d4861b2e3c1864315972e3c5460942f588923472173c2511e190b8e02e823a85931a4c8aa422d99b20112108c3ab074e2cda0bcc08d1b7105d618a824d066905162718b2106e904ce13582c8801734bc7b040018266000435087fb0fa61f04112800b206a051417c85dd008a152c91b822702ea2a448f282b304ee16e477f85e70c622a320bac6a10ff61f04112800b206a05142ee8c0c828b0894000800b206a04cc35087f90f32158c2f2814514ae258c0ba8a8921d62a1c7168a8482eb295c33e8963206a179435087f90f322a140a3895b0d762a1c5468465143105161128001001640d409985630bca1a8440187bb0ff21e6440086d70ff61e0c0a2817924ae084470482e102e905e61128acd12e6299c8758ac11c5a2aca0a2c00b02660004350822503f605141bd82e10bf5051681a85630bca1fec3e086bb1c262b7a005c22502661a843fd88010dae002c2c58b5b0cfa131c30e836910061eec146814524d22a0a0a2c78320ba206c8b08e090b824f7c442842710b9002e09980010d42200c3dd88010dae0da411281850a9a2d6c30e867d098e002c5418883003205d417090870bce1b0c0a28a8482eb44f41bd81f10c2e39a2005ce0927be0b849be400182660004171828d0a9a08941b4800b02ea23ec5cc88ff17522c1c47e867d045a2e9435088030f76200436b87b082eb002c099854d0d42200c3dd87f90eaa200436b87fb0f060004171828d06d205d40bc881b27be38248b085c1084e070416280e905d2406c3a5806700d223543ad8363065105e611286a10ff61f0449c822d146630420bac6a10ff61f04112894f045a28cc614400b8abe0006112818506d20b8c14690050ff61e0c40086d710061eec0bc82f50ff23e7433b84f5000205d443f888105220b9c022400190364f7c704916125ea170427884f701d20b14174901b0e9a0004005877911ee0fbc8ac42f582662a4480287fb02f2200c3dd88010ee61402173c2f927ba08b627482f90c9e0a0c7b09169220a08cc116834f0636465c0d0849682f31534099822502ea13a480287f91f3a200436b867705c60be41468369112e2b344498895052201140bc82831ec2089c119822d23e60e748628496841f200c3dd88010dae1fec3c19161167505d680287f91f3a1fec3d287c10cee0b8c17c828d0266153411283690c3a131c10780450c9e0a0c2ee93dd044e287c8f991c50ace28ac2a386512296132c92683f302ea0d3a002c17b09c6461c39e800485c704cc2a6822505ea29ac33e869d0ff6200440186d70f762b4400c85af0f822a5445c88b5141e25dc5768e090b824f7c17182e705364b6c0ee86fd238a17fa17ac2f50266153422e8225003243ac09985ec8947128c57e45eda00a200c3dd88010ee61fec3c187c114862a1c83d8a9088bb40143fd87830423280c5448acd04220a8422e43f39532343c54342f5844a04f434c81330a9a1a843fc87991f3a1fec2b183b508a612d42af82f507e627641bd43f3a4ae08940f881f712320fcc934850f0cee1a6425a8563076a1a245d687591bd23db21f9c3f321b90bd6112856301a203548ea82f5069e05ec28a9269175a1a249628f1f0c563e1a2c5c2f920dd1536112854d04de463a2a6d06f04490bfe811817b179a48a4097917321ed04ce1128133239e0a141124133844a04cc2ef8225026619cc27491568267089409985e11e1e47b417f826b0cbe444a17fc5e11e1e47b41a6826b033a31f2099c133027a0892099c225060e168496882ff20de40143fc8f9d0bb2158c2ab81331bd20eac1d38c8116f50bfe17f917c8a2f0c6c6d344a38512128a265d3870cce497a23ec7af25a5089611284cb1512295c33e89bb01e2089c34e87fb0f821e941ab923713f6011423e855b1f4a194428b816d219a452c54883e3152a179c92f911b150e0b841fa8f6100b21532265c22514ae19f44dd80f1044e3e94328854b008a132c5418d3712c5132e4dd8b0b107d11f611280f1044e3c4c546409b86aa026a22ec3a7122e15b2112c0f1044e4ad434e87fb0f820e9c2b641d986320892078c1d90152252c07880a913a207660ec80f11c65076622e835503b226fa22ec0f103b229c2227c4f9263107660788299074e4f2c98389450b16251a0b3c3ad08f903c60b383690152076422784cb1fe22b1c14682f90b421d4c866837b09da4e6410080f112da31f422e84c113ea277c42c85ed13e5132e0b380a9089e07647f88ac70bde0be49a5869f10061eec059837b205e3f44734895115d21882227c1d9099602a422782f90c361a440b390cd12a21afc15985e70d4209dc3fd87d326ca01122e4c4ed2145113e3488753202a1afc30785e52416113c33992fd0b91) (q (ReplayFast.packedGroup 6 0x3b6c20d80d907ba331c07c80ef01ee3b446ac8e790c56101c210851d0899109e0df8edb0836032c06c80c3017e43fc7e58ed51db20f341ee8087080200cc0118cc71f7a03e407781531cf23b446ac8e0f08420b1403381bd20b1032e0df8edb20ee3b5c1eb80cb1da9109672a884f1c1d032e07c8ed100d606fc76d841701ee39e40778d590102032c36386e88197015421084031db20e3406583b7091a36d2210c09704da3ab2065c3b9019615dc75641bf81ea03ec6ac8cc70842447c0df8ee101f603fc73c80f51ab2040476880c301821b7c3bb84251dbe109c8938ed50c76164419191b10c420dfc76c85af080a107c1f64427998e0194040882f0d8d109676e852f0c76114a210c0fb198e03fc73c80bf11dd06fe07d81bf24aa109c76f81bf1daa040476882c501f6331c03280f51ab200ec07f8e7912a63f2c76c8421080a203c72a8425223d109e0df81011da20b1407d8cc701ea356401d808101fe39e406c842703824954844895381f603fc06180bf22222ffa477cbff02c2254a212c6df02023b4407d8cc700ca03d46ac808101fe39e421286c78d8e3b4a212c42508423b5c9448ed8837f449c76b842502023b4416280fb198e019407a8d590076020407f8e7901b202fc0df88ef0dc642247528bff12a744046da41bf81fe39e40df8ed292a305ec7fe494f8d4e3c5a188c821062124264848c90927311248a248eb84de09741674747999e24aa300c3e302da13dc3f7417d82fa24640c18eca823f1774141903d220a047c4758435171e3ed4495458fa376391227ace6b15d10b56071903085770b542084169925e059c15d84f50a8614f4354858f0cca2e3c104801f02d20d3227ac2bb0022085215dc01104e616a44b88eee82cf14f4273816701e2406415d857707690aee29e84e702ce03c413680f104d632ca0b3c5ab12720aec113853d09be40645618a93154a1d1c231816709ea1e5402287c50c02384c5704939857614f42738ad9139a0d5c11a8a0c8e8f406429e84e71b350aee2d3863d20320ed429e84e70d5a16ac59c8ec10e8e09941f282bb1fae28323a3c53d09ce150c19180230e8e14f435682bb0a7a139c74b493389e64b1c69a48ff870610143a08aa9012923ee2468c0291ab0c740a386a711ee235413990a521a2342475381611bc923de0ef86c507a21d5c01981551aa523563538e3e844308841a548b594ea2b341728a02912f29e44b781e71591225624083ba8e371c6c88e4893896e143a442c31325aa01ba097c12f1f2d220e264850e90ff28f47bc485d846a02a242cc1091fca3bfa41fc2c1186d20f60db81b302262daa403c0010211182e6738ced09723292005c00b0c150fbe1f78cfc8fdf4654334816c8fd7152c7d08ebf0f4d1d6e1d39249249e15b2158d38305623eaa265c7fb0ff21e947ce84ca8e632e7c5828359167d1c2e0e9892e8c4b2d145c78c930c4917f63f585810eb50b9e5a29052849b47f485d41e39b5232d40ae8e0283bf0f4c1e880c3100d0336066831b03be17f4126869503be1a6425980cd1dba1c2c62d833500de080c0f182e708962a3c078424d83be033403785fd04991c2e18e807d04e209b46bb86f59e0e3ae4370c2c1107d17f634c84b310b10efe4d883c9133d093634c85ad0c5212cc76e806904061bd47488d25049a112c1e88f3d077e01f4467827104da35dc7a38c051e0e330c040841718750efe22583d10d3212cc67a89ec849b3a446e881e300fa09c41368d771e0e330c021819312f5078e6e88e91063a33ac971803d1d4a1b7c370870b0e061fbc713884f1cca041c0c3812683bf033418d80cd1d46093403781e3077e21740ef43bf849a0efa0f1c3bf0bfa37448d381e31b363cf42718730877f1a3c354424d819a0932164c6ad04e209b415d424d8966070e34786d4819b09440e18699096616b41318ceb019a1a4c2f78f3d07b63d1c31d9294819b070c34c84b304c60974128824d00de0b2406683bf0fe236ec1e889ec877f04bc0968c8b0d8a3f7428783be819b3c1c066883c877f3d3410a89a719920efa164c25901e1070e16481c28bdf44248ff86bc838717bc037887f05fa17840e185ab09660bf478385fd04a2220c1d481df8966077c22583d11e79220e2fe91a71ba2366c066c4e3019921fe2f785ab00de38e20f1cae107922ad20efc4b304063a440ef899d0792078a12bc1611d25070e12b93ce819b476441e8e27019a070c0bd8e648427084c22184451495084e1098a2690c3278c759481f885e332a2f7c2510b5a1a3c8aa4333885e1892185c317061501be19f91170666094440f85a90bde12c409a88a300de0cfc8c785a910bb0ea42fe45ef84a2207c037881f067e2174272919f0bdd21762d4833f096641cc18ac31517cd0cce40f85a9067e0ccc2588dd110ba207c128806e90bb16a4258833f1b36228c8c78859875220f2199c33f103e2164272919f0665216612885a9067e12cc8d388a30bfa01be12c806e907f08a461b483d8a1e2ae47a648359a060a7a19ac663066903367138ceb063a39b46e880cd020a40aa417ced708463b7a40fc25f067e416c3d8cf0f0b591bee16086fa8f5f373c6e583d71b991e4e75e89070be21eb23adc4370a811d66225929c8e9b09dc95b474b8cfe305a39ec26d0af51cc688491b107a20e5426a47198d1e) (ReplayFast.packedGroup 6 0x36d41698d591f9606240d081931cf2435c83b41198232215a0c4cedd1f960622169c05b0196028c90c838d076e40e453d42ada5e2327a0f7d1271dad07ae3238452838b13941da41bb9f963b5a0d0cedb01c200ec6da80430012068466381bb1db2478c8f541bb8eee06860e28edb007636d402180091daa22f43768705024e00ec6da8105020e10920c4c429022a31ac73c416f885231aa0a7c0cb21f230248334139807636d408281930086002436c870d0e06049a08aced70852032c6268115029e331c8da845708aa3b7c09c8d59009e02940a183e4829f00ec6da807501c6053c372872d02de06140c98d5915aa49520b7c42901961154004851b0a5e07ac0e08ede829f00ec7528db4822b076c01d8db51caa041c0c381bb022a0624394871d02de053c92a418983b6045466380e3007636d472a81bb030e10a400480cb0ad207aa08ace55085200ec06584550a6a04546ac804f0362028a0a7c4b70a2504e628d813905a639e209cc081084601ac01d8db50012032c0e080dd032640c40f582bd0e56411438781d51c1e12740a74115807636d428d80091dba14ec73c90d51411025e04b838b0bae3b6c04b838b1f963b6408a8cc701ce00ec6da803d0a36002409c8fbf216e1e2a09cc0971b6e3b6c1c58fcb1db204541918ee10d8a0f3430c80d301960ed432d80a90b362d2208ac403076e016c6ac40979dba3b5476d83dd198e12c42d181de80773b74156803b1daa1234213403b822a032c04b880b198e0e246ac803b01b6146c004841b1db614ec29a852f1cf23b7c0e081391db2107c1c184050312395437881ef03421b1c3bd41a186d23b640d08c4d07d612dc3888ed306de3b448908c0e8de3002439586c78dc6447a0c4c18911fd04e67e582ac822b1b1c76d80cb0342202c66382ad07ba3b54246811502711b1e0658097055a3134215825b22710e2606581a122610ab60d082ad1bb63b52156c0cb1016494c66341a183420e2476a41a18de235640d38e79034239540dd8057030a025c3639127055a0afe7d68cc6855b146c0048c4d01c607ac395872d0dc60ab475693911da23b74158c84b22710ab66178c4d055a0aa41588ed11d9e20bc15f46c78d8e1c6e0e290768d8f032c3638063198d1b1e3788d59034e39e40d08e550376025c28d8009030a3b6c07581eb0e5a3b742468db70d8d1bc604b83891daa1bc438d880f07123b5404b8c4d1dba123489c85730769203e93890ff20ed1c6e3788185012e066c72a871b1f46383a38dc2d30e363b6c66380db0dd247ac76c87779f9641da378c3891daa032c02f820888433b841628ed087130e7404b84e7019631344058cc707ba3b6c92a842b0711045e21d8918812f032c4058cc7012e3b5408b83dd1db5045e04b88cf019643e492a40979dba032c031809709561bc41da90770b4a114a08ac117022a0e2c62684208de3025c21346c78dca038c004908d1d59109e02f90f0812f3b742468ed5012e3b6c20dc0cb101606a61ee8cc6812f032c04b90f9119e495204bc48f0d8d002676e841b1cf2032c0048edb0a76025c6648200812f061420d8e7900123b6c29d8c4d0eee066c0d48e5518163b5487a80971ab21bc4663803b01b6002476d80cb1f6e116c76f8429084d1dde20d8e7900123b6c29d86f1198e36d40ae8e0f197e414c20d8e790de2331c6da815d1c1e0744064806f02ad1bc60048edb08361b7e73c80cb1f5a3b7446783c58a760f1436f929309691b7e29d86d18b56114a1e2c53b040245e422c4097878a106c73c80970356002476d86c7989a171687a8452878b106c73c800905a63b6a175c07d198d025e0048edb083639e4065809704020b4e29d8edc812f01f4663841b1cf20744707815d05a5002600480970dbd002603e8008812f002403e809685a70cec6da4097998e025c1ee8ed4812f002420d8e79189a0cec6da815d1c1e07440df8157066a16343624009812e3b5400480d321e61b7c04b8ed5038b032c03140099dba025c76a82eb0d8e383c6ac841b1cf2032c0318cc702ba36d402f81c503fe03f484e81850a62395476f810b00123b641c6916e838b032c04b8ed50d8e383c0318cc702ba36d424681c5231e04d20e2c2eb083639e43638e0f189a032c04b8ed500c6331c0ae8db51da607240338d5901c208040c2819b2396395408582d31dbe106400481c51db23b3c2e282a700310b4e0708081019643fc76b8417038a3b3c1698821078a3b8476c82d120b247aa363c6d10d8e1b7e21e90768da3106c73c81d102a600ac0ab884f1f46032c0378fc48d8f106c73c8fa31b6a35644278e55031a07440a98103012e3b5487f8fcb1dbe002476c444d822223ea175c0971daa10f420d8e79019631340318cc720ee09d41c58db71dba12042468db502ba383c0df8420812f356407080cb080e0f5c1ee8ed7198e09b410482711d5a008c768829d012e0c8c3788ee10da20b1417544218b1a0f4220dc0cb0836331c2108e0f02b61132210c84f084111364058db48843106c66384211b6a032c72a818700a601f47568d5904e23b449c48ed28843106c66380cb1015106e20d84210699109e47f8ed8884301d40ed884f17fd106e03a81db02c236d45ff831321a106fe08d885681f312dc94b40cb9dba032c00880cb01863b8407c90f31da903e62138edf037e)))) (q (q (ReplayFast.packedGroup 6 0xee016808d003a023c11d85dd0ba9003627189508013002476d8049008239e45508edc8013002476a804b03510026024838b079a0c8c36280411cf2313400481bf214a0cd42c640098092449c76d8049086e3b7c70781cb0096331c0738ee100ca003476c808700121b8c8368ed28013012c66380e7007636d401e800900f5012e02580411cf2003400490d700fa35cc4b1404b80821b7a024c049008239e40e8824e80933b5c0208e790196383c0278049093a3b7c76e90c9030a01f40208e7921ae00ec06581191ab10126027804b007636d47078105001a3b6476b8385083a01ac0208e79010e01b438687790dd633e41f684b70b5e012476f84b91caa025c0c2819d1ab2010c04a80df01321b24768828d041609e48fd8ece812f010473c81cf0306007c7de40499dae003476c8385083a383c0258097079601b4386877907da154467c84b70e261d8437580411cf2032c0e9804910423b3c05780ad1da6036c72a8d550305036e1b485e7001a3b6425d90d90d0e0c8471840af830a036c0578e5481b706140208e79007636d4045819d1d5e3564768804301be0252057c009110d012676b800d1db20e1420e8e0f0096025c1e5806d0e1a1de41f687130ec2013c77085f90bee09b40248eac815b010473c81d3019602ba024c03b1b6a04140208e7903a6032c76981c9015a0124057c2050a623b72024c03b1b6a01243818009030a049a056c36906c501b6707803b1b6a00240364097807636d400487690b2601b69d18ed2809f025c01d8db5198e00f40258e0f020a003476c8ed7070a107403580411cf2021c00490771dba01b4770804f1dbe072c08686cd0e1a1c5410587790eda0fb41e585af24a217e482080e501b63b446ac82a523f5025e0258e0f001a3b6476b841d008239e424e8edf1dba074c298907707923ee47e18f830c5212dc358806d027233e477080ad0ef9013e0208e7901960372025c00d1db2012c76d80971daa10146ac9255008239e40278fc6812f383c0258edb1dae02bc04b8d5881bb14cc6044097808239e404b8edd01b600ec6da8105001a3b6420e80411cf2021c00480cb0a76114c604814f1dbe072c09c9040815f012c76d80411cf2313456a81ab1dba14ec2e2404b801a3b64200804b1da9025e86b8cc6809710f438d4041809605bc6ac804100ca0baa020c09700963b6c28e80eb001a3b6420f81c1010e00ec6da8009008206548184041815e3b5407180411dc20b1406e8ed081c7012c0dd40dd809605bc6ac80af1daa016c16581a0815f012c0b78d591db60f74175404b815e3b5404b81c1001a3b6401d8db50012037402580e91ab2101421f82170dda1bac277870f01c61b6476b8e0f0856075488840e9815e03a403e92548097012c0068ed9015e3b541c1803b1b6a025c20f81031ab203a476b80e30ef20e941f540e98196313407441038706101421f8aa907d503a67d48023085603a487c8a29014503a612d90aa81c707bc0068ed9012e107c0e0808700d6040c37b40dd8096003476c80af1daa0e0c04b803b1b6a395425c8c6f0e4a1dfc1d28740809700ec6da80af1daa012c04b800d1db2002406e8e55020e061c25c82ad0251037676e80af1daa025c0e0800d1db200ec6da8009189a037428d82171ab2045407180e9198e3b4402782b0822b002401d8db5001a3b6404b81c1015e3b5406e851b042e356408a8e0f00fa062210bc4050db5062676e85350a3607bc057800d1db2025c20f81c109da021c0048cc700ca0b540c28d7909aa49542388fa8822b037428d81ef007636d40578ed50096003476c8097083e07040438009019604148138217208206146ac849d1dae3a747d440dd81ba114a081c0e301d20e2206eccc91dba02bc15e810301ba495421583d30b3e12aa06ec0dd07ca356206ec1ef015e3b540068ed9012e107c0e08087007636d406e8193080a062408a41039daa003476c803b1b6a002406590570306007c08180a304810af684b80af1daa003476c8009057a35642028986857b31340d290f4855b1d9c63741ef815e07bc92a842b07a63b4c2c882d11dc107be16982c31da504e6323863b084102be15e8e0f007636d404b81ef0db21c3c39582ad00120afc05787ff0a36032c09c8d59185e114c22a82fd085e108215fc097057a383c0f7803b1b6a04140068ed9083e070404380092082038c15f41ef893a07ba15ec00d1db2025c20f81c1010e00ec6da80091f5a331c01e80e3072639540ea90890116032c15e8919085e3b841688ed28727331c01d8db5001a3b646ec8096855b00ec6da818503262b546ac42419ab2085e2028240822b4e9c37b40979dba3b7c04b8115037705bc1e29076822b045476f41a1a41a3b3a0b7c03b1b6a064c0d04115819645fa04bc0cb0076045487f8437079a0e540b793ff012d05be88485a30965045621b8216801b3f2c0b78d59001a39e401d8db50326068408a8edc83130024413416f8376003473c8edd01963134214811507263ecc9d782ad21f1003676e816f1db6062476a81a9001a0f166ac80cb009e0822006c0cb00763b740c48db5001a39540c68119878a0682006c0811dba00ec6da80090232383c082800d1dbe072c0dd9043057a3f2c76b882f093a410406d80df0713331c169c2711da106ee0c48ed51db60f5c0dd41898076) (ReplayFast.packedGroup 6 0x2a240098acf1a1e28f45634241a4fa004a11cc59d158d08c610585a11591082e10581ef041f16ac566420b80262b3c33c820b15361a743fd87c115122f7c42e8ac6841707bc5668a750026177c49f41ef802607bc5638a89040b152422283a71c2648fc3e387c10bce17a43c487e5008a18d42ee828305c2174c7b083e30122102a0f7c1ef0b522b3a0f7c85d0025025e34385f1012d004e80b8013159e097c0098acf068a16a40098acf158e083c351804903de2b2452f8aab0792051c10285ef1f1e388a102c1ef15922b1c2a4820504162b32107c1ef159215241028acd00262b3c7dd820b95a217c491f8a88840b004c2d58ace83df004c2d18ace812f0d641f940138d2e082c0548013202e09ac04b4013841e2b245688231159a062417088b502722b1c0f78205194e004a118d017042f04e42d38ac6841f1674105cac70d32075480b420580321a5a0f7c5770151075609c8ace837f2a240dd85e91592168c2a58a89159e245c93641bb8a9648fa0d5c09910fd06a66e786a71bd9068697987c10fca1efc7ce85f11892347467e882306b906262f8911a830f340c024416f868a12c20b3c4451c260e9c931841082532b0c0948ab4829f40a457541418c2e454a094c1291525049e7f185ce809301240a0896c809301242d389728093049c0c3404192ee012402085a9029e25b208cc5f108a220cc316404180920464254816f12e625dc4b1844502ce0102024c16f12e625d4024812712d904664bb896512c604644b683ad02de25cc2228d1d12de01242d18974823316a44ba89770cee258c0b78973088a0464480804b053e179c74d804482df169c0b741878b5225d20a7c96b12c61ac41d38443030e25cc4b3930d029e24cc40d900b05a21ed43db836b0f821e0c3b8856d08220f841508564830f258c2b1818712de131c4b3418792da01242cf897482df25b402485ab12e9059e4b3868109ca18a489d84ed17b234c42358d22829f15844b341418092061c4ba40498d3205040a7804912e64eac0b3404982de01244bb914105b105be0b7897300922c3c4bb40498d3204e4024416f82de059e34c80010212059c4b1416f82de1a640a041678312059a0b7c13902dd059e4bb804902cd06264ba818921b625ba0c4c975031225949b98966831325d44b0818912d2138450a898102f64a9c4a88108831306244b584470c62179c30780450a9626ba0c4c67312c2050427291811301061e020818712c60e9c70987c70eea2f444b341878b5625ca0b7c961275626020a0c975100e05bc0a0896e82df25d4022854b100e40343fd87d302de035c4bb416f92ea40343fd87d3008a152c40385f71fca16e20b3c975029f260409c8960809325844b18049029e25ba024c283273a179c024414fa1b625d209cc8850001049e4b18967015211147cd88010dae18d41708127194e2582094d233008904664b1812910021b5c92485e7023104a67cd89668233258c22280a90c6a049c4b08119008a17a446c896f0c6225da093c2e5046a255a08cc185105a0da45be896b041e1a8208acb7d03f62564022410d86620552081c3c911a903ae937810881d30c4c19e40e78a7214b40b3864881c708d414c40db9b06489469340cb89c6216c32f9360815f05ec2f5876308f209dc1f180ada1a60d4204bc671003213ec8b64095824a2962036c07d1079016602c809700da011411a887e80b3025c03680450bb6013c02c867125fe025435087fb0f22284c1ce80130d5e474413584fa812b4bfc04b806d008a176c3388aed1452025c2aa85db00b22b040278aa3159a0254802406d8b5e016497b806d15da19dc0278aa31582118c34e87fb0f4a34f2036c04f15460164560846324fe2acc7bd87a680b3025c0568acd09be0164338806c80b302b456684df00b2025c054817b04361ce432e84ed0a062bb4193859d045902b602c80970152146c11a930280b30164517809680b3025c05488ad013202b4883821900b2181c4c992fe80b3025c054805d00b21c8497f40ad87c6013c5668aa315222acc2309304813315540b6823104724f1c1fa8036812f2b5c559804f15463e6c3fd879118fd025623184ca809f013c0788227012a2b5c1128f1318e2416c56f4095809e03c411a92ff009f025456b86f3012a2b5c027885d260502565598a91074e013c5668f9b10061eec40087730ff61e0c3e0867b1522006c0468adf07be42142e48aec811b3be4022404f809e02a4272867300f715d4357404f809e2b042358ad700f6299c4038001044a29f47cc87f91f3a20a4576884d09da461a03dcad70d421fec3e0804f15822a4493685470a922b7c34a83132591013e0278aed00f62b5c802808d0626062c559408d95da299c403800114fa474411185e7207901ee0278aed200a1fec3d2807b15222df40229351156501ee272867300db46bc97f404f809e2acc23284e50ce601b456b89b3096e45b497b927e80db03c411382250d420ebc3fd80450f824e3c8e28ade809f193427288ad009e01b456b88a3000101b6272864d009e07ec81a8ab308ca2a445be919f008a1a843fd87a51f4248cc0b584ed24ce06cc07a9270809f1a7c3fd804f15ae467c8e8404f8fa629f433983531416460402288070a96035a025c5eb21bd01264ba82232756257a020c5a312dd00f633c8b710b11)) (q (ReplayFast.packedGroup 6 0x3b92108c3a70036428c421417182e208940ee8211144a0a6c2768785144613bc510429b844a05c44038211142228940ee867d09d219cc7ef91b30425084611281dd09d219cc8c08806841727ec0068a8683bb0774403800102e20a6c1088b37143a2bcc1d385dd0cfa110c00d869f169a1fec4008783041610245728b508423000410888a88537000459e88a91535093e99d82c51f21077640382250002083c14d81dd150a0034543933b049e0b160b583e30fdd077695a869d0ff23e7440382251a1e2a5c52c800d104a2a9c8668b0f100e1a645f28239088e343c83f85b3153d05c609c841f0d320bac0b8834d06260d1a0b8c28d058a083c0ee9257003205c40b592ab26763fd2175c28d058a077492b801902e22ae4287869909663d320b8c46b179a05ec0b8852522e50ab61569056858b077409c828d1dca04e41ab820f051a0d4c955928f1a2d0a6e68b81e59a1e4ae20eec421041e1a8440187bb10021b5c17586b106ae0a3434c8353202621f443c85af2572343c537867309d246cc11c85c11676206c70493df058a4b6c0ee81e505361bf4789847c863f18b418f851e88430bac20fc28d05310bae35086990002107c11c92950bce1fec40087c10fa61b5c31782eb271e108478988a11145108600092950bce1a6420f823910021b5c14d862e85d7011444782ea883f000494a85e70eba01142a586a121161fec3e9870688370f2484292af094d102e56b8aad153a2e24545440586aa214a077d04f041203bc0d941e3996e078a200d0d706c90fde6a383f3844a2fd21f6c03722e64e4a1f5c07d118a08221efcdad253e4aa4097411783a6045a1e5c847254a371424943af83a648e20b1c34502c50ce60349336812b257c04a89b685eb156c2c88fb30b9d058e2d5900705ea0ce41d78fbb200e0bd453581630be2152491f8a5685eb0bd402443c59efa1d5c7c342f582c60bd42d18fbb200e0f141c98ab6878b401c2d182f502c60ebc1e2839302c617c42a4923f15090f160b182f50b46401c2d4839315590ebe559816305ea168c8038a6700920e4e0a383c911ee38fc8688de487133ddc7c485831de50d767bf8f6f07b2346219ac3d107a600d45d141638b4616a40b18335153e1aa433184e5231e20720b1c35d0b463eec57181ef09e62a340b18ad30b4a2b7c221904d1c91058e2d1835d200e298c7dd8ae3066a2a7c546816303de13cc7ba838909c24b9a1c4c1ef06ba3eec2d18ae309e60cd454f900714c61aa43318491279a1c7c1ce876515bd058e0f784f30cde13a4024816315be46cc9e69308866b168c55790070b461aa433182f51f762b8c5318335138e298c23b8049026a051c45b8d9f09da13cc27c91d7041e3b8c55e433588c20bd48c781ef09e6470c3c787991fd2012217ac5a31f760cd417a838915c616ac56f8393231e07bc02484f302c62a321c9c2f50b460e4c54f83890b522b4c22e8bc9008a4a0c7ba43938b560bd42d18fbb02461aa4331873f234e124c35684950746198457181ef157a2a3456f9165008a34847e48f7487130bd41aec5a3155d0bd62d5835d05ea1aa409186630b462a5c1d1873f0926125435684530d8a085413683e518fa17d21aec1230b563eec2d186a90cc60bd42d4835d071212543628bd687132a6c1c482b1178e131c5c243899702131c5e1435d8b5216ac35481230cc63eec8c7849b1d7a4a04168901d120d0bd617a8fbb156e16a435b8ada85eb0d7417a918f0b5616a419e89cb138a0e0e1d5901c86bb0bd48c789bf067b049402442f5867a07bc2d585a915662ab41d582f4867b0cd480381ef09e601240a3927b1e990cd62d583350d52048c33a86630b463eec8038a6314ce17c419e873f234e07bc52b8ab9238d0cf68038a59200e168c5318a5b0d6e0ce62d48a60866b3eec8038a6a86530b340e483250e7634e20a6c693254e472493781d7029a1afa16bc2d71fed0c9e38590628647066c09a43218e1627c217ecdff196205746d240b78aaa41f405b8b8f0e8d058e107881b0f6e1ff47cc8717088e4b0c23084650c522af454f8ae109c2058c5718933045a1c7c8758f7482c72af40a382fd1afe210c44b8163024620ea17ecabd217a1a2c33984e111420bf45039181125e142c178923d06f61afc060821704010bf614693091eea40d463c90eb02e64cfa056c17b01590bae91b804485ab3dcc24e8e4285a70d0c06640e78a6e039a168d28105970e9c280413180be112c0988cf50ade2d4a15fcd5b00310af627993708563112433342ad89d211ac914918702f60e348088ffd244106ae9e281aa84f30e3c44a424f8cf61b9a08dc3a50651043608d810c81bb03fc06e424197ca1a1211cc05915d508c61fb83fc842f07ec313420f83de2b3c0df81d5042e2b320f7c20f03ab07bc56485a3037e2b3c0ea8001047107560ea80452756004a105c6d70f0e1f1493683a70a8e24a20eac1bf0416075412f8ace83ab08c456381bf0d320752118c59d159206fc0098d330b5209dc77f8ace841706fc009820b158e08c4567859d1a661cd45644231841616a4563420b94be18a40df85630a9600045678aab1512082c568868b00922fa40a3844508a60e9c19c8e471c6e01d43538d1b06c9082e2688a88837f082c5648241008a08c456681bf0471090653a893f04162b242d182411536) (q (ReplayFast.packedGroup 6 0x6cc907834e810b495c0be400b8016020e14187e9207a02741a781d70c2d020600181a080ff0a0c51b4013a50e48aa007d02f2159000e00983530006003c3fd869d0cf6219c03f93ab010901fe43b800f0ff63e64001400f801e01fc3d2808500260da40018081037e1014006888d049e2242040cb0b010901fe4408081001e021c04187a51112453c03f8085000602a4078800d124101fe3d2808500fe226c04c81ee81031e0c0408888810b021400180450156457a042c003010a24f4054801306a608d4438408580060214055cd130fa902160558085113e03ac058859d128103ae042889f1156166444d4085810e021410840ab834603ac44f80ab0ff61f4c001808504563bfc08d422b8b4e021c0428949042315442de41a381d6227c05587fb0fa6000c00983690212021c042893d0aa24b742df40eb81561fec44d800300260da408492a70006004c1b481090626154c22f87a50106021c07584ed099e131444840eb8006004c1b480ea801f003c009c00300260844001887d03460004009859d1f362432108d00d113d004e43e8013042208aa040c0870102468a115c8850006000444d42118b4e22aa0f7c083010e07ba009c87d0346004a08dc7a50f06021c040821112460a2c08d42118106021c26184651221004e00180010026226a08dc11b125902de14180b68027000c42e800300021fec3e98087010a004c2dd92b70606227c2f382110c622502108c0030152089c3e983030bce021495b889f010e16ec108863110e908463e983030f061d240438081010a0a8c315840d1101004e0018001002621b43de8671042221a4431808701061fec3d2914f10ca1e0c8b091b710d5084633887fb0f06218c8b08c9f10d5004e00180010ff61e0c043808111361304338835710a628a40099159110107be444914f1121068e442887c8237456447a40b18006021c0428c27200902ae35080038006046c705409fa54e132493740039162046c14d800310fa003e1a9885e8007084400180ab001e027c95f400f8006084405580b11f660204007866f013e0e6c1fe83fb073210d45a288b91ec606bc0d183490a9a1a3444f8f93157210220d1c081010a359c6b286b31abd027e03f8f61050640f456e8435013d02c60418081010a4ca411f82831a8902ae0018081001e0844043848b02e635ec99f80ab168a06dc6a888b90162220c6c640b1810e02043598d8f085e362428e836d11c102ae0018081010e122c0428d611af605cc141821100fe14540588d8d279a0bcc45c819f1ad635441b788dd09e22382007c2110006021c0408085001e3584245828302e6068c6bd93cd01564cfc058c081010e02146b086230a2a363c6c686b3058902ae001848b042205dc0b980c326b6021c040848b0df235440a9850f1a7e36344d3815f101631ca007c2110006003c05591c101620e6c1fe83991ec607bc0d984e91b7507be10881a3279a108420f8425085102c603f82831f9213dc56e40ab80fe0fec7b0828315ba027e0b982ee801f020c04080850df22d146a2828307f5000e04f82eb051a19bc055800f000602c40418087010a109c1f692bf1cb20aac15482a503de44ac7288e5b0ac6393c11587330e9e0dc417441ef8cde0bac04f83ed03de226a1f6c5f3257907be213866f0106021c04292bf1cb20aac81a912b0106021c04292bf1cb2393c1528e5b06e2235c46e88db2232238a04fc2eb0106021c04f85e10bbe492c45c85a503de23cc47888d711da461427887a90f561f5c40b915f109a23d445f8313232907be44d8083010e02040f7891d1536453c1d691a883df224404180870102461427887a90f561e1c3eb8817081e457c1d688db120621348ca83131181027e04f81ef058b24dc21488fc83df0bac04f82c503de0fb4213c283069d0fb6043842711da232c47a42c58106021c49888e5129a24948c284f10f56205c42683ec813f0bac21b809f11ca23e44a68443058a0d641f6d2a711a10b1622980831ccd027e04f84e300fe00343a18701243a13b41f684711ec610fc46b88e3058a23a221fc8b9010e021421f88f5117e1a0c1ac8c62887f45841628781197a233221bc4e305d6027c043808511c224c449b8437001a1d0c90e892d099a17ac2dd8f630fae232440a8db0886f01fc26d847308e20fb2214c083010e02044a68927123645648b3878c884b109c21288e4884f021c0409159058a1e043d18818884b020c49288d10a462452210c66f010e0214470892d126224dc2dd87d7102a3454464817b0d1e0c4c2a6441f810e23e447e88f5119605ec47642eb834a0baa204cd5d1b2a160c6c3411b823622c414d811b11621024260804910a643b409284df20022242204c11b1162058c2548888853713045aa411b8536046c45888910106021c446846509de1e343d3879d2012227c2cf893911550a6e08d893505362472175c4c121d90a6e485808304be0bac464868b0d8213b414d42eb926e097c464890b010613e414dc86f1081046e14d88b103de130497e88b91112220408d888c858b021c0408085231a456214dc8b1009219bc26092bd10a61a2c12f86c125fa21dc2768889116e2232108c66f09824af20b8c225100e077433984e92302000480b81710002129433e854f09da201c00082110d3a1fec40088030f821e0c3b987bb1486) (ReplayFast.packedGroup 6 0x9445af4121824228b451c8da11445048636e84be81d3028c00f812101d218348ef801f2252169c2738acb056e45ac48c931527ce174409b41218a56049a074c5a70146021c3ae93328147021c0518298817300b400e93c50475028e051801f051603c412c80e88147089442e808717e9007e05180850242021c00f80a30cb202e40e6c5db14520a6205cc121010e02e40cfc1e51df9053e1a989fa824302e4348868b15c204845498ab50f722b62090c68b0d2202e45708ab51526169c5c4823881c7038c05440a38d161a4c093812101722ad40518ad8824f021c0844121803e0a2c34585b50d222b842d386651586053c0228551152634340c840b98d162a9405c8117810e345a05cc0b910ba1a2c55240b98d162a9454e801f0d26021c084822509ce19648c08d16803f007c043868b017219d434f869314de2a6c0ee81090cc22a742d382391506200436b84470fba3e541ce81cd13f902e6349801f03ba1a4405c8629022e102c5694117803e02e433a80870d3e1a4c084820f022e19845428a6d260e0d4c1ce81cd13f5045e1d287dc81731a4c00f81dd0172021c02c85a7157629dc8a4894a81731a2c05c85a7047102e6349808702121a2c33a869f0ff61e9456380b90bb208e205cc66100b22ab430181268163003c1bd40858cca45a200fc68b0d222b8455a8aa5003e2b643dc8a92803f1a2c0428239154a2ad4107869115c2198400f82350bc615ec1ce8b78803f1a2c71c868b003e176c34586590cca27741a686af033e3a5a042c68b010a356c00f40858d162a9455a85a715b20214051c45d0089021633086031fcd007e00c8e96801f495c007828b03f607f400f86c10d7e16c408b401f801e07ec92280870516046c0fe93990cc619941a5834d0e22060c00f803301460ff40588d9b062a02146168bf1077a2d3c54940b18516060c0188711225e139424d90c902421b0c2f19344801f491400780b106de1b0410b86be8163003c9cc924504023f4491c80ff016202e435f91ad0c6e4bf205cd0150cc619941a685a7096620741e984e125760992058cfd10236003c92280b1114a13848df843309b612cc1e540b181623faa007d245010e046c007920301720064302819f233e291a05cc00f0d861fa416d8753248a046c0438fd1026a366c31085a70acd003e92b806f248a021c08d800f0032181410b86bf0cca0d340ce8c2d148d003e8528087009212bc92b93990d620da484f83af0402003c09a8d9b01b22ee46cf8dc71bda019c0e482c306c61d7c3a880b908820bb208dc6bb010e046c1a2833f24ae2b84024824103ee07d40fd81f10c2e1b0c276830486df452425991f6860b021c55a8a691526083c0a3841a83eb07dc08d834524ae0c140fa86170d8614b41b78315810e3a5a182c1f7273208020fbc11b06e603fc4c881f7068a021c92b800b1d2d08c61d386cb1c25046e118811b0f6108c62d485a7010e08c40fe8314846316a404385a7062a0a2c0fa8e9f060a21241c68230860b15541828376862b12cc18a4087810e02a413583988737176c39e43058bb644fa043c39b010e07c41bc826f265503ae8848eee810f102433a869f0ff21e640438405000203ac56380010609102604380eb23590c165308abb155a38b40244099a3561b02043c39b03f6139c043839b03f6139c1f3906f060a141c04c44058d260cfc3fa43fb885e42ea1f6c0011fe10e6e1cd80f104d648ea1cdc6990b5a0e6c19f826b000214847f8439b8d321ec21b7c5dd100a45d430b86be860b42a41bd40eb851603ac1f68019060a1fa436182db22c603c2182c28b07f60dbc92b88a300023934276850b060a0dec0ed839a87db03ac92b88a300020dbc1f6836f24ae228c00080eb0c2a0fec1828617227a3fc21fdc50d02fe480a1f6c6bf22923fc2075c2f906f6076c92b88a300020a2c1b78e4d01d60fb436140eba4ae03ac301800a81d70be41bd80eb24ae228c452836f05160fec20291871c5e3f44735862102662ba2202c0011c9a076c1f643fb86de495c45180010516393417c837b03b61d4c1f6c4ed0737378c563439984ce0dda1b7c67106de4af414585db14ca00621b7c0a9046a0dbc1cc89bd08f617d21ccc36f0732169c75e439986de02a4145885d136a0a7c4de8357086226ec2fa8f9b10064a843dd938086e301244dd812515050dbe05484e10ce20dbc2bc8fce86df1a6414584b28673342c720815f1d510c0e1a1871901990bae1a28f0e85372a0c022922b1531062697480a8807b17c42a4831d0d4200f46be81891e263e7c400883f0f9e1b5c83488d3221a105c076829a84a30944427939e85d3416c1d48298858b244c89c89ec822b169c02c8ff5022a2792001c003067101ce00180728523000c14842ab80063e2a154c0030da505460018150854b000c36742a3800640ca0a4c003029104fe001813e8537000c47340b9800602e2127c00320c908ae00188088423112452942058a0e0c420f7d39b15c106fe27884f9162106ce353891283431ac42d5818f958206840c78f528343068453941a38952058a0d0d2451589063e543820502fb168c55e411b8d161fd2075d39906f5033e34993ab24de033c94a8507031d02c6332834b1a3e1a4431086c3271a4cba005c00b219a047a055c4531c49026636180170a81021e0b9837b0362))))) (q (q (q (ReplayFast.packedGroup 6 0x40c78a0502860c1c1ab906f1389050e502814306ae00644e241438b422b4c80687fb0f22050c7af418f810e000456d90050ff61fe47ce8197041e021c56d818f032a2a2a0cbc0170002021c56d90050ff21e642f08a61193e012405186391559065600b89c50bc21e44357819501463dac64f8a9d032e083a0cac08715b64bec54e84e51d86083a0c7c0170602178464092bd0145050e00b85d9206a4af454e80a301574bec54540a38146050c53940a381464914055417da12e114a055c19502fa06840518163031e12b42748837150e070c58d8bdb028e02ac22282eb180102ae0c780a3068a0bac05541c3958a063c2878a870146110c0e1821709e60d1417584531e91085e05185a917b9070e5438443158a028c1d381c30b460bac5578d1d17c1070e54380a3158a063c287817d09e6131c0e185a3163d070e0ca817d0342028c0b1818f095a13a441b8b3283432654543818f1342028c2d189a5098e16a44d1418f832a028c1a2918e82fb028c12f80a30286085c5af85ab16c22d5c0be8a6f0b52063c5ae417d8286028c46f85a90605050e0a18abb0b52028a0a1c0a302fa028c2d58ac1046606845628549028608f41b5874a8287050c52e80a30686070c05142338286297405185ab15820d0c34781a1158a085c55e867f0be218bc3f387cd13aa08f436a42178b46028a0a1cf5302862b040ca80a303422b141ac8683150e085c4e98283041e111c8b486691fce05b42f383e31b6218cc40882e10f0642fc048840c842f2a1c0a18ac10146068456284d1008908462f58044828716ac0514115802e050a051c195158604541088217158a028c87d85df26aa2b0c11986790d3a1fec3e08e13150d085e10881150482085c14685a726a9085e12882411586045410b8109032a28f455d4251848208442d38a408483005c5618115042e0424108819502e2139c8d9421786262b0c35087fb0fa6085c8a1823384662af211dc36d190d08ce2d08210842f085c111d3ab00890846561821710ba2b0c10886a10ff61f040228abb14662a1a108cac1158608cc80287f91f3a045453982170476297411188230bce084211dd3ab042d08ce08a8ac514e63d4c0448194843708bc2748c8d092e33749744217822a3fd2108d14b1579045608a8ac302722aea08acac3032a021c2d38ac1022a2df41078ac508924a2c7414115958621745618087158a065408a801881630be405841ef8bce17c40f7418f8706063a0cac9e5032a2aec2d4885d158506564e0835514e6084456181630342085c560821b0952083c5438b9108a6143c55c83a7032a3da42468dee843727041088ac306aa29cc0b1856315320eac1fc8135076a1a9c6e54217842216ac56142118ac627041aa8abb027229ca090c3f3024203c2100c31d07e5005e00b8273040107f607d842f2485005e3388673042e4eec108801703fa16843ab401783fa005c35586490cde19cc008821709624ee20fec1fd042f4eec61c41fd83fa085c9dd8c66842f0f743378673170612c462f41fda77630e40fe93bb18964eec338866f0b5a15f410b85950856005c6298c511e8a4e9461f42178ce219cc108cc6507b20ed462f41fd84d6080200bc1fd0ce219cc1da826f18aa005c45d826f07ba316200bc26f18ae09bc1ed8c592742191c2cb9331002d08063378f1a83fb09bc1388c32833306642fb85e9184507de60c8bf31835066630d8c1e832f110c1d2819508fe1e543c887870f6a10440cb8526832b110c0ca819917c6466c20840138026487a0fac4f103e902de51e80b683eb118c35c41f196aa00620eec211041d05de2f587d513f105362ce8d330e9a2b82074c0a301d205340bb86a10ff61f040439275128905de0518087128d0536051808717ea021c2d380a318e203a40a680a3010e251442c8d7e81d31a6404380a302ee03a20cfc26711d505de04380a31f1905362ce80a3010e2fd4051808708ce251a074cfe107ed02e618c900e814705dc074814d0282021c093801f033e02e410d81dd0ce2155411b81f103ea00cc051839d052621242f391d10d421fec40087910dae49240a78af4814703a409381dd0aaa028c0a685db03ea0fc434c839b0b3a0f4c5e241f581d2049c0a0819f017205dc10d81dd046e2bf20f8cbcd22e621420bbc17703ba079611b80a882ef067c0748127011605dc867817b029a028c00f81dd0ce24ba422981e5073609ac0f883491bae441a0f8c14d01461a6400f8397178907963388391069233c20eec0e9014607740a081e4833f03a405181dd0282021c0548efc8283049c044c4270506177404182b904663d8417d808b0281020e0448082828305dc0b98140829b03a40938117010e028c0ee85a71df9045e0068b0e81d303a49d581170152048612c826b063503a6090885d01d1048635088030f76200436b87fb0f4a028c00f812123924a9c1d4827702d605345cd8ac7063e111c545414d8d421fec3e980a3029a01142a5829a829b1a843fd87a5041e343c543928d23e9048607480a301960532074c0872026028e0cf80a301d204842738127219a467c3f6419f824203a406741218242049c0518b7d022f045c043819e83cb021c77e412186264a9c93784ed05161a843fd87910f4a05ac090816b0d421fe43cc87fb0f4a0a2c043835314de215425f8b5725da) (ReplayFast.packedGroup 6 0x8d40c280eb03663eec28d826f05ee09948a3835d085e0fec15c80f517f207b40e38982846b030415d41eda28e07b4662829d18ed07b62b583d91b0a3b1a075c2731f75030606080eb036709ac7dd40eb818209b425480c101d614ec29a81ed1ac604d429786a724de3e3c0c340eb85ee12a407582350183030417d80c1036609bc7dd41b3818206cc283892e836712a415a801d005e4f4c1e683b7036614bc22b863f19950ad616b89190a1224ba075c3b50365030634580eb0566030436082058516142410242878952099e2d483b484b714bc49740c18b4603ac902868b0b560304133923c82f33d144aa40eb82f2096c35684e709ca0ad41f28287060a16ac2d4830705da03d407582c4860f4cc428482c485db0bb41838507199610bc2a14307a6ba2462182c59f0c32166c1da93a504ca16447fb428784b614a4665853509ce0f9427285a9076a06cc2c88df084b716ac12d84a90b520a1c03e83b505ff06cc17bc5a31be10bd601190fd03650bb69228d9c850f14bc07a881f08ad096e0bc892f0a12141c14380c104b604540c682b99f761a2c2d1827308ae17bc132418d9f760d0c0c642879cd6246407a854484b724bc2838163050e03d412d814e850f2d2c2a2418d8d161b04345818d16aa0ae40fc870b1f760984135826f0b5616a4145850706220a1c159834b076a0cec33583a2850f231c2f2828712310b6e5268a3b0206285a0c6c2b90e16058c34581ff01fe0b1400b818c858b05a466542bb82c60a620c6c2b90a5a1a2c0b18fbb0b461b1438581ff01fe2fa413991fd0fc239ac2d483b5079601240c689bf136e040c4e3418d97aa24240c68df902ba32b215ccfbb0b5207142d182730d1616ac28d83b509ca0ec422b80c101ea0ae47fb86210b52061498f8155076a40d42e18fbb04e60984135826f0d62012474c8e0d1c3a0a3c0e38e7f041a0ca470242b9a63e055400b82b7987a01220e2c1c50a890ab62ab80a282631f4c3e0854b0b6e49ca00bc01702610a6e00b85808527005c2fe4291802e0c2a133c0172301096600b8a3484a3005c64f4241802e457211ec017236508ce00b84d28437005c9a04217802e44aa105c0171451080600b885a83db005c87441db802e43d20eac0170721073600b8fb08387005c33641b5802e0b12093c2f51f66423a087c445074a4bec6d081272142043a03dc04b01d206d402780050d3208e435087fb0f0608d40e1807b141e2a545358387074a104433e8b1480f7013c34c82390d42200436b807b039a011446c81db09d507360e18699009e08e435087fb0f0600140e681d50bce17c44248a8d07c6049a0eac017000a176c027869904721a8440086d7249218b40ee8a2909d507362ce800483871a6402782390d42200436b804b01d200145538a8313ce167454f4127874a4d0a03dc1b5000a08d400281090d320d1c02581b500f6049c25a8577038627b2093c01702120734002407b84da06d2025c00500f633dc0254087846a06d203dc1b5000a08d4002804b278a06d411b822f1f2e013c0ea829925fe021c34b8fa708923a0c95184ed01462b9c1b384e1030220e2025c1d5036a013c0028127046a01ec02592fe80f7005c0da800509ca01ea0eac005036a15dc0ea412d87664f1409641d5809e00140ea8b7d08a606d4135826d0386244a096d189025a086a0eac005024e04240ea80450d42200436b81db070e07b45fd41db8d42200436b804f264e4bac170906f03b9075602780588387412485341b5815200120d0c8310e11053e00b86ae809f169c002404b8dfe384434b801b8892012a002c01b000a02ac0a0801702e208940848a35094a19f40a785cd1a2d006e002801b2572006c05581b5034240143fc8799000a0894084828d14ae012454286390415006e05581b5034240143fd87c10ff21d5440086d70f0619dc0028141044a05c427383a7003649b42b685470ca6005c08491b3009e24a422285dd20fe1044252836b1e8a0caa0dac017015600140a08171044a04241458a3501464aac2528981257211940a383a7003606d42e48842834302ac00286a10ff620043c186d7002e08940b884e702123b948d99169152a013c2ee86690bfd063e91782ff25f9050600280ab002e05c49098225030a042451a869b0ff61f043c18a6d074e15b48ae91d11202111415d907e815700140558b59000a02ac57c814112fa1a641a384b30ca905060028efd002e00140558af9040228d408440ab94c20d4c0c780050402050c34c80ab028204b40aa834709662ab443980488283080484b8141055a292451d8a4f1bc2028a0cbc6030d79065600b882b1f99063e00b80050402042451a8efc8287001477e800517ea298448f80050212050c1ac8ada82871a743fc8f9d155a003456d80a309f23ffa055c0050d3203a40848a9d07ee3bf4006814301461fec3c880aa828740145954005802e000404383691132298456d867d02862b5c34d87fb10021fe43c886d71f3a00141468291008a17740c78a351616327c17b418f80022b5c0ea808700022b6c71e81d50002464c53040058002298433e814315ae1a6c40187bb010e2b6c0c781d50892012c022800520f2028a002ca0506ae271444e8a8b10364f7c27681db0009063e0a1800114c219f456b869b10021b5c1f681fb151611143ef86348287)) (q (ReplayFast.packedGroup 6 0x3c3c1b4828d15d23604134825519fe3ba403b85ec829b04cc25a85a7021204d408a8dde82674e542ef91ed029a40bc8f681331fa213d20a6d1ed0bbe0c042f080bf01a6073c100834f27c60a0c32485a11256003c8584145a12e0da407641438f0a028a0a0c3590ac104e62ce812a8003000456c4131800207ba096c001029904a6000812882570004570412780023a5a090c001276d04560008b38821f00042da41098002366a078c0011c7103b60008d4681d3000424f40e3800222ca067c001115d02ae0008ab481530004549409f800229fa043c00114d101ee0008aa480b30004577404f80022732025c69324de431c80a8313069a169c1008847013e0a440c1400580022bbc10882388003001402c800101c62fd201ec19903ed006e23580a2800b00f400d804b24ae4eac027846f08da0624002404f807a016400d804b2756000434c804f24223bf400d804b007a4eac05480870259013e01e804f0036012c9d580050152021c2ed812d04d609b409381b4807b00f4027c01b0752012a01ec03d0b4e00f400d80590002177c77e403d807a006c9e8804a807b006c025804f015208bc11b8f9700f600f418981c2807b013c42e801b00961a843fd87d300b219943498695108600f48a18cd280f7006c054885d043a0cda027c0a30036012c6a0801b00961a843fd805900020c4c77e8aad031611943d2933b09862b1c0678b9f07d23082002c0050002221477e401b8002006c0278ff10036013c000807b0ae202aa03dc00117e9013e42e801b137a03a402285db009e094427580a3074a0682027c01b01e203a402792ff137a01ec33b820f200a1fec3c1879108921d1408784ea81d3006c078807b009e0a641b492ff01d216747ba40e9a00a200436b92eb264e03b43e78d2702563bfa043c2890ab101ee00d80e91f4e03a400d800115b605e4043401b81d2006c08a885d1dca0166442807a8037042400d811502422df402c804518ea4c9c644836b05c241bc5864109803604540908059021213b4644804516fa0452084c059027201142d7932705c241bc1d48108803704540908059041e41ec051813109da04e400d8044827307940a2822f015104c602c930f041d0456074818500022a7456d8131041e04541b4928f155904560008adb022a083a098c12101d204c41b48885028104c60008adb026229dc77e93ab028504c602c8001008a17ac9938f9f05c241bc1b58a768243048427382010002169c5028efd06a641cc0a0412182423c3c19f807a824303a410780010b4e2b6c08aca77200a1fe44018f9d0f760af455640f1910a0a6206bc2f102fe0d3a057c16d050608ca01ed26b1dc90006057803d27561a843fd87c1181a04e4000408da0ae028a000c001011a042435083130ff61ff43e980f10a9605dc06b8a9481e30114046c0f1007a1774897808c81e300f49d58170800300f408a8001044a03c435082270ff61f0491b813927562d02000c115011a00f40908b43171a000416f83a9254e2e5489980a2824302342ef803c822b04541b4808d00b200f42b185df0241045654a808d007a0454098900510061eec0d98b8d172a08ec0c741b386d2042480287fb0fa61ac404681c703da20340d984ed26262b9c2d0832e83db02341b48109038e0c4c80288030f761fec3e987a50f824a9c1a5816b04ee07b491b931326ca089c35980f10b4205ec5578ffb014507b65c58b930f1a13cc0518e77245227820e3c6b1254e08fc01441b3971631745c94131811a00f49d58130831f2e3462e8b94826300f40b88115a72a0162046c08d015f158c002408d838e045435080e9015e02343fe8313008a01640bb8a94811b1a843fd87c109fa192c1d6808c815f02bc08a8b8101d22e1435087fd007a0c4c0bb93ab16fd02be08a8aa30366071c09880a3008a03a435087fb0fa602bc5534131838e0c4c07486a10ff61f4c3d287c1007a0a340c78131120a2f4c2a5927307d248ac02683a104ee09ec1a88469225904c618986a110021b5c3fd813103162ed20c7c18f038f4eac01e41b38272251a08ac6a10ff61f0408a8227246e088c01e41158d421fec3c881c701464d7c08a8a9b15061a8440187bb10021dcc3fd87830f82290c0d94115807a045407841c7807a032c07841b381d2157a0c7c6a10ff64ecc1d587c1246e3fe49d941798ae2318209ec4d5014500f609c803c82070d9c051403d8ac6001414c813d0d421fec3c881790532139c08180e91dca345c11e91d1007a210c174935f0145040e0bc8563000a0a6409e818f0146040c10591c90b0a0b1c2e1929482f305c414c92ab02f20ea40514179a02e05c46a0933a82073b9480285632556062c18980048107020c2e540eb890e33ea060cf351e5e12e472f406d8182040c03680eb05fd01b62d585a905ee03043538103125e14a429880eb095205e43d7806d05a201241ff8b31031b11141b8417980da04d2081c287018103ae12d80c1831a03ac0d98fbb0182071c2d585a3068609bc17b826502f210bc08193a503d9040e5288a1b147e040c4ae417981d6071c17b82651f760984668826f228e1a2c1a18be90b4616a42d581b301820a2c665835d1f8608c407a81ed02f22572118c5070b560ae20e3c1c70bce3fda0bcc265087a0b6c61e8e0d024605e42c1823114220e4c51041c78c52) (q (ReplayFast.packedGroup 6 0x1ecc1f1855b1f3a173c2f3808480ff083c03d80d100b2169c000807f02d601dc2788121263901fe06885a70002016403d82ad08c6048495385a1010e04ac34185491a0e195a039c07300fe0222068c00504160064078811b13b902de05b8f42819f01dc0258090814b4cb404e406b80d6001403580a520de049a052c06b04de0be48c7812681432d1c16e406b8b520d148c7806a80f30f6474684151c4501ae0b181a30b460d1403c8369026a02946e580cf035214bc29d87571ba646e46d18dcd0846070403583d9190a0284138826d04c6001c6e08daf0df60022067c3d707ba37340ef8c84814b068c1da407980f2029408483451e1e029403c810900da241c2d187ad068a1e4c75e837705c218bc3f287e70f821f3406785a92501033e2a492f311a60eac50040a587ce01bc0918dab09ce07ec052858b1bce06c403c91d7030e05bc63d40a58fb60a1409181fb09ce06c42c58dab23ae02940248de7187a14bc0f18239088a02a2052c58b1b560d140b1879b0a5e01f4052921905e901e60918079019e13946d581fb00fa06c4427818680f30344073810d00f1039e27280e70a82068c0918049022a4ffc331866b00360a6c85c80ed04e603aa08ac4e501ce150409180cf1b56162c61740ed815613e402c40eb867203ac651815b197103ae09183d902c20bf2073c0e7067e4c92073c1230092035c29784e501ce4ffc331866b052609cc0f180eb05fa0f7427f40eb82c2056c64c83d71935039e09180cf1b56016c81a91cd20dd035e27284990a8a14fc7d6936681a307ec067c0cf03460012067c1a3024d032e8a681b6817b38940ad8e8e816f3d2425c8e62803f24bc9ad801f01a244da01dc03b027902c61968812815f006c01d8492804f009c25180ad85021792051c1d3226d027e25b8518813b135c051409189b2028a044c4db0145020e26e80a280ff0fd4051407782f6028a039c4710145012e27180a280771384051402989be028a012c21f0441007e007923c801b01b4190400b871e03aa002c005003e1a444538005001e08e4054800b008a00340dd8000803f001400782390152007c10784470016011400680010a9604ac2f4824b1632341409080a307c648a405880ec803f003400080a900160114002800f04720a2c05183e9003e04ac2f483a724c1007e054800b008a001400680010a96003c11c801f0bce48fa00fc005001601140078239001a0004054828b01460fa493c84ed02521ea43c380bc801b04e42f180a9000a003c11c800b008a003403d801f004a083c98580a3005204b492e92b707c609dc05680ec8053002c0228005001e08e400685e3003e009410787d30fca0592012c005001e002c2be828b041616c491e400d800a003c11c800b008a178c89780ab06ea083a002c0050472002c0064005815218a401480010016001401240298b4e08e42ce85e300b218a405b812b008a15442f880a90156113c05180290f2a205467e84ed0076368403d403b95ce0f8c2228d0480531f3c1cf4013888e02a2006c07701da01dc04f800f00b21784105820f028a01ec00690dd0146004c1a7834b02d60c4c52280868027003486e80a3001e01dc04f85e10416051403d820f008a169c000854b00b209dc00980870d060d640fa8b1d061e3432009c00d21ba028c0078077013e1784105814500f6083c02285a70002152c02c92a702d6004c054400d808a003c02c83e3005213b466b85a10255002e0718283001608e403b80ed220a40f41a784350b8e05cc179804b013a488a005c5dd050618a4071803b01da002c02c8131110a021c341800d01460be4059822700e6452c2ad86130c2205b41f180af10221ad42788247041d01ce314811e8077038c31485dd05060a340678a3d000200ec1b4858b143e002c327820f00fe01641138073025500ee071803b0c02020a01dc09f0076022402c403b9022177414181310075020e00680a30f821e94041809100b1020e51e8001219a020c849812a815f1f0431480e3015e0164866800b025603b48e28a3d000102be3d2800d014602466fb80aa810b34d40554025888a016492487e31f3a1f943c183a710f601143ad82270076027c17c9377004900ee6d893ab010d003601d85cb0bba2c5c00680b3050602147e480d701d902160548091035600042ad8167025500ee0d58085019600ec0b680af07ea145a065c2830cd2157496a83510302369a025d1030a21003e2d5800f01ce425c00f804b0b4e032c08b800101461b0402284ed00f63404054404b80960da4078404b8b56027c00780e700ee0afa007c04b0532012c0738d5b2416003c1bd863d0c86053c35f86c3099219940eb847513d5012e02580e705b1012e2d3804b0b5601dc1fb410f9d1a1a9c75340e780da02a40738115003e01b42d380010516028c022854b07d2043c09986bd09da12f462187a6826701b414580a3008a0fa42d380010bce182423c81330255045614580a300da169c00081150bce1824301812b008a0fa423c81338faa1f0c70941158d7e44bc2ec85a700da1a4409586650516028c02280010a96384c3df87d123a648aa073c6030bb20a2c3cf801f032e42bc184820480ef01dc18085e123da039c0a7407782660c042d383690bc2012425a814d030a053c08a83b500ee085c0d681a500fa30c203bc3011e22) (ReplayFast.packedGroup 6 0x40218e8f00a2008c1b28f470682014c2548531064602dc04840538066010c747805100460d947a38341095a080c5a284830212066c051808880a300cc00080431d1e07444278153214a00ac08e83170d1e070c7a380510952080c30e82d280a3000434783170386010c7478023095a14c429b809d016e3f2c02c856f2169010e0118ce902c24ac47a38dcf089a044448990811f96213c88080b701a6040c6dd83cc804700040118043017a373c0288f4700a612a45b581350226139c07740538002008c02180bd1b9e014488a8f0500fa35d440580d91c4a3d1c256848d1e62011c2d1826304da077c0048eb71e7608347a282c104520e041e3813f0485010e000805f1e8e014c6e7884f1cc6041c011807d095a275c6ba81af00da0c742d58043120e3af42d1826304da077c3d680091d6e3cec1e182a51869017e0008f4709524f4c4eb85a905a5014e88080bf1015008e011831d277e01f413182711d6e35d400486e11e09008e00080f700a642949df880b00fa08240318e251d6e373c01180391e62019c0828f470a623d240e5810b00be3cea085c3810846098c13880091e0a301410682c10545014e07b805300720822029c05304c60022029c033260238947928b4501ee35b46238e630216435c798816500a63ada0b2c325054a0dfc1c083cd1e75058e8b982810695055600986c50fb1043e0008df10792043a0a6ca8d088a2b7a0a2ca6114ce347453141398c3e0002099c343000100ce019800082630e941d58b9e825b1b143ab920082570eac5d841298cfe1a0455740f18b52000201dc03b04ae33b2035c2cb1ad100ce019816300d612b2053cc8507b63732037c3e1234a1dba030c4f909e227a2019c001068a00cc037806124b6000403081630066122403790ed055e0df2030d15b0002029c0d18060814f03c4053800105d6282a053c88500de0a7c0008163006612340d1820f000211240d4812b214a4c944eb80a702c232ba078c00104be00042d4800101e20bac01985a30d8a01bc0d18129041e272c5338adf156607841e481471d1a4294711412b800206a420080bc825300040b186a300661224240806f03460d5c4e184491aea06541508eb681e301bc14f40338002058c01982710d4e0dda019c001034616ac229800101e2168c0b186a700de068c48983d307a2034c7e8803302a646e441a40f18002058c35385a300de112c2d583d10346301a037c00102c61a9c037827106ed030679b8f4b07ae3d02037c0010b56068c229806e810f021c060406f8002068c0b1806f0d4e168c2d5879b01e2050c274891307a22ac41bc89131f96066c071810881e33edc8c840eb80ee0222037c00109d243b4024800102c61a9c274848d242a01bc9ba879b00c6068c09685730b461b1435184810256340c094836501d631b46428ce501c2105c09880f122b60652098c001020a058c353837704ba3dc4004815103920b3419283c1049d04b632084528257000464b812b1c420f641ee8e231c4a168c3ab412b992e04a60008163091a168c36280ed06ca076c229412787a2244a090c0770699047e36287571e420f74792405d80ba2ddc4d6405d89f2017208dcaaf164613cc597411799c63cd47108d6f1a523cda08ac19b0405021e30583d9010d043600990d1265a124a02ec4f1132d004e00085a90025015e2d180008027004c27482bb0001004e009800100ba198c354846d09ca00dc229810c806f16ac00040138002139424288c7263e43bc02b80370716004c08b826d0229045e0008013263e231c242805721de00dc1c584e50d5a0fac08ac5ab1355004e242805709d2000424784e502c6080c2d4827300260ada02ec13b09224a7c24a806100b9043600082730b46305202ec0010b4601741f282c880c31b44000405d84ca112c1e8405780024a94272802300ba1254028805700bf168c1e8405da54a139402d805d0afe114a02ec001254a018402d920500aa017413786a880bb000434686a50d8a085202bc05f00ba015c13281eb2409004e00083b9263e0554347801306621aa2073c00109ca068c25480e70276099400d93cd049a03a2073c4e5233e039c00084e5034601b425493cd002e02bc07491fd217634c4079809e81d30004036854526620342073c00109ca12a4331881c809f0f2427c83388077374c88090e08033006c01d40058d1218e2000c005009e039c0004005800a03a2000c001000a006204cd1370132224a084c483033602dc01d40f19976381c0ae8dae81db0f6c8418dcc81d729ec02d819d248a02241dc8893071602aa071c0c107ba182a055c0b70153182c1ed80879e7e398425c8f38810b2abc27c92e080ff3c841ec8f2280f7338403d83dd07b6034c79083cf1e4501ee7448ce11a5a05848718dc880e733d424840599e6233a41ec8f3a802707543ac40018002176c105903500fd000604280e7041e02ac000805901ce221484b804908ca13bc04392c3002608e202cc00501ce00640718072800300140738019000202ac090807b01523f6c3c887b500b2176403f4059841e08e43dc844702561aec750805881a3034429f40e7800a01ac07840d18762027a039c07700361494274807700e602e494892f8810b0014078407f855a01ec231820f01a20164278807f047202a422380050032194440d8dc30256)))) (q (q (ReplayFast.packedGroup 6 0x266a008c07500ae009405e853b002236ec09340118022009403a80bd01e2387c0508f208023009429d80230a6201d42738011033a244c7e580e301210046012853b004614c403a805709ce01b407889131f9600441e883351ae60e5400481e103c600c416680b907ba04b4710815d022d01d6012805703be01f427380bd00ea026c41e853b019e008a04dc025017a010a03ac02500fa139c05e807521ae20f203ac02500ae077c03e84e7030a02f441e853b0a624efc0fc904f004601d4001c3d71c4635c479f81c901c222f420c82630dd2000c004407580ea38846e58eb30136034c55783c304c6054400440d39c423cd424e809a819f3c841eb8f228173009405e806d19c633b427c850480ff01fc670402780060d6c1af818a804b068c01b80270046114c0138023006e4cc40ab80d50172098c013802301f6033c0c4802500ae00dc0d880d90226034c22b842d1e51035605c8263004e008c07d80570eae00dc22b842f1e9d034e27684f9005214fa05cc0cf031202e4013802501e2015c0d88249027e05bc08c816c819f00945de80270046009401b810108a64cc422b83b104e2139c0ab8249142902e602b803715be00dc05c83c9156502e6013802300ae1d5c79e40b788a6008a02ac1150892063a013c057004e1b1421e803703623cf44ed805504da098c1678b8f0411009e21e802500ae06c47998e9107ae3cf41e9910908723d342a18b350a3a2b42012c1a3004a009c0d7409b9e5a018c6724027804a035402b809b0386009c129800901a6055c083866508263c9c713901f059a07241a680b7033a37446bb8f0919d609c413686f4813700940d78025013604e433280b7818607041a6409b8026124c3318139035d01c61e284b91cdd014e107844915bd009602b803703620f4c029809b016e07940fa90c100e207440d1802504a6407c7a68f4f023501c60fa817101e2015c0d8817901fa06cc038826501a2068c12990b50fe2429413a8e6d232e017406740b780a606c40838665017202dc273853d013e048205cc1cf069902de02b83d30136014c078817701ee3bba04dc05300ae0f4c07880370362026c92b80b7019a430485281430026008c4c480b9069a19ac248849301f2413c05540b9839e066c0d98e6c816f004c0d881b9027203cc04f86650241026e009805302e206e409c83cb0e45014e01b90ba806b3cac00440319f96442409e402d85aa3e12012d1dd04ca09b413181d904ca09cc1318037016a0b3a010c071018602fc01a80310042015c1ea8025002600b401b809b0bb602e402983b9269e03a40be8264813702dc012402d806e03c401a802d0042058c0d38035005a00840b185e50135009601a8021005a45cc01282190695009601080e500e202fc018802504ea04cc0ac8137056d0396061803500ae0f54080826523ba004c0728643029d039608080c3006a015c1ea80bf005a09bc17781b103ae067a068d2e51f0d02de009814e80e303fc07b80c3006a00841e6826501e20ee2013c03509ce02dc0ca80710cca01b407890b300420d340b9807701a207e41048265006e009a05bc4e701e242cc01a8107006e015c1398071004e0992038d0e50405009e01a802d0042114c013820a807f008c13580f1006e02dc13285e7007e01c4039c7f100261c9c02b8169038a03cc5c7843b013e07040444071804634447798f811c8e3b247bb841d04de015c78e81e5058208ac755403f84ca008c1ce806d00ae09bc0398d111de63e0478e8e471d923ddc160841d01ca00fc03882a902be052c39b415f955e092c4cc4073804609bc03681331a223bcc7c08f1d1c8e3b247bb841d01ca00fc03882a912f2052c4cd4071807e3bcc10682c1016e3e047238f7702be0e1420e8eab00e201cc7384203a21614f2100cd1104fa364200fcf8707120212000c01f000101b6036800083e30c0c000409b83e20002019c033013507fe2d2800083f700cc17341f7929e00020fac0331ad907be019832700010036019800d000107b689a800082d305a400041eb8066225a0f2c0330c49078e019873083c300cc58141db8e3200020ebc033061903f601980fc83ab37c400041d380663bf20e5c0331085071e01991d0838700cc8fe41c1806642720ddcc79000106e64b88000836f2cc400041b5a7aa00020d9c03313e106c67dd8000835f00cc5a241ad80663b920d5c033257106a66658000834f00cc14c41a5925e00020d1d27700010686019887883331a9400041978d1e00020cac68d0001063e0198b66831700cc5784189806629c20c3c03314dd060e0198a6c830300cc4dc417f80662dba0bdc03316c905e6019820682ef00cc0ff41718066080a0b7c03312f905b6019898482cf00cc53c4165806629f20a9c03314ed05160198a80827f00cc4bf411d80662db208ac03316e5044e0198afa822300cc52a410b80662bfa084c6a70001041e3548000820b00cc57b40ef80662c0206cc03316e902f62548000816f06a400040a580663072051c03317390276019814506b229f453c8d1d14ed01ce019811480cf3d6c78e8ef31bda34448168e4680bf3c747648ef31a22391c0dc815d045237b40d38d9080b300041a191d7264a0292029c013003601cc0574051807a0eac5b4404384ce0002011c049004601441b28f4700863f2c60580588087) (ReplayFast.packedGroup 6 0x592019c3530bce17c42fb8359008a00cc81e81c703fe176411e820b206a074c0d5804b041e27f41d6858e806b03c401b8ad680630eac0c3401180222e1a001c059000500be1398002805b0664001402b84de000a011c26b000500660848002802b00540099264802b000c2438fa30026015c19d8fd5103a066c0448019087a03740fd81cd004609ac32090bb07f6104c00e8014804b336c6608cf3199a31cc6a78c9c802b009401580150972390c78c8ef11b163d6401680df0fed005672b8e731cba394c00a8d4a80573b347258f1f1eba364c6a78ef4804b01c47b940238c8a086c05282a7069d0066001801d04de006200ec2610005006601b80030026413c243881d1faa0cec0a7826b1f4600648c1801d17aa008c1ed81f71efe3b1c7b982c317562afa011d1832716008c6508cdf1a3207240a4402399be0a74662401d803a3c74764829d1b2100760c2805f040100667ea833b209e048c02b803f003207d40d786210b96170c1478212803301b4039401189e245da003c06d000d003e09980028013000c0848264800703c4001400781320692001c011076a001c0f88002800f0044004806d001e0094045801d005e023c05d80c908b603c413c83bb036a00d41e680068023008c0088025011600bc04780c9036a4f4c00c83cd010d008e004806d000603c40664011801201b40184009806e0024078801100ae008c01581ad038e074c0e584451a3900ae07880110046002402b89fb152a2a3454881290be2074c97985490f7e1f043e487e50b0e320c1e481888013002402b804104b202d4015801101e204c401d803d0ed61f1c3cb80431c760d82021cba1175217a45d2404180560044001800901e2076c09a8907076a04c46e5402b8056004407880230012000c07881db076a04d402b8dcb25021eb475e818d1a3900ae008800901e2015c12c80b5005500ee00181db076a3cda015c2590006076c11683b51e6e008e1d58d488023000c00480f100ae076c54e8aa3154e2a7c54b85490792234c3e587c105964bca004c057001100361d5806e801300dc22980230012158c001819702ea0034066801101160074015802f011e4f4c94d80a8806b000c9e980cc801303c40048845019a000a004c0030012250c06640098012000c0cb8175001a0044066801d005600bc05d80c5018e03249e9890f253641440bc804e8023009425680030206022c066400d80061fcc0664009800624ec06640078156020a001cf5101e2015c0068003006e001c0c48aaf15662ab41a983ab14b6222c04040078022003401b800300ae04a4107800709e6002415883c91fde12841d587a11652205c41240098012306c5938449028100261d580532315001e004800700aa454408e400789e60ac41e4800702fd00260c786b702f5001e1d58fee800700dc006800300222a6c02b8a97153e0ac455140038092009400680570022001c0d783d30012000c68d904f1225000e0118025035e0f4c0b881850d62028c076803703ca00d403e90d7019e000c14b4035a596387c3598cee801300440fd4007801a1ac4008803b0012233c7d6808d1126001c74984f9037e06241ac8e88800f00ec00488cf001a1ac40088fad011a224c03e80071a76365c714819313de0182003c00d0d62004401d80091f5a233c046889300ae077c0ad8dd304c607f400380350109002601180570076077c03e800d0d6200dc131827104da00246028041008601340238e811d16353473a8063002a2e3c74a404d80fa388469d8e171c0e018c00a8b8f1c55011e011841703be01f40ad80471e0235bc6e58eb3002a202c5c780c0808f06f401281df091a018c6e08daf000e2e3c79582aa808700947118f2d1d1a12340ad8dcc808301a41eb8e231d1a35c47818eb5037a101c02382c1053a37cc220903e8077009400680571a06346c6ee803b0046244c1ee910923fe33b467786b300f500ee01b802500ae1d5c6818d1b001a1ac4008845913520ccc7c1807f1a561acc01d4031895a0092006c0110086003c05b800d0086004400786ee801b0124021805703aa01041e4803100220094256800d021e079c107400d804a00340f78ce50046244c24680ec808701040188057002229ac0248ad103ce2adc1e481471c4637f40d783d28083012402b8ae300ae2abc0078011004a298c0f58053028e37f40f7802280630624020816d001e004401840418022010408280ef001e042c22480b68083015c0a3814503aa388c1e481668063114c4c480228023015c018801103be047c6704011804a02f4008804100623c8c3d683c925320622020c031004a02f400881351b9100c601280bd002204d403680311b2e001c642812d00da009405e8011006204d46cb8007014e008c29d8d030081001e03e800704da09c41318daf1b82353c0044031920e02541ac8181067a061a008c025017a010c02b801100621d5c8849270806300dc078801100ae009403a80bd122610f4297804d1a060284018404d804a015c03a801101e200dc489852f087a061405e806d0a364d64018809121c2014412c82e310c2013403c8ce5192e12740c48aaf01360eac5dd85fb17962c241ac81e88137062451d8bed17d6025c5894051804a02f403680b500a234aa048c025017a0282018c06d1bba38847968f35093a0efc55789991a3a)) (q (ReplayFast.packedGroup 5 0x14551800788920ed42298009036d001628d800300920eac8d287b503ba45ea001c0f102a60034107806d028a004c001816500ae059c68e84450305000e0008049030e004c0078111001a083c036814501e2054c0c480070482060409a8125000a00a400183b51b31004e00080f10062054a006c00101e2054c0c383ab001a110c0c1400d806e00040c3800d01e2054c0b2805702ce06ac68e81ed0359003600081870092004c0788153002a083c02b83ab02ce00348d2812b0f6a0584293401581e2054c00a80010061005600a805702cd00560368145001e044414681a1010200ea009c001001e044414681a1030e00dc0b280f100ae054c1d5844902ce0204107806d028900465768adf156600cc1e4814701624822005ca6706b20592004c00100d5001e0078111028e0622000d2570032015c0aa8037005e001c0088001005a005c229800880030044003801900ae0554078802f002600b40be80091faa002c00a80eb206a224c04c800102e606ea00ac02f0032015c0aa801102fa002400380f11faa048c007810d003a00dc0a181dd007e06a400f4011800e0064011801d006e03c4008813b002a40d41ef812f03b202b200ac019005e015c0aa80468023006402b8155000e004401b8013002a00f41d88456802301b400c8013005a02fc061937b013e006c09d8015007a005c07a903500ee489a003c02f0032004c0578027017e030c0109217000e01b404f937a800f006405780c30026124c236903b0932016c05f805702aa003c0868023003a00ac01b802f226e114c0688039000e0044033802508062f52003c02d000d00e601b8453005e006402b815501a200b4003805c804f0064009849308da19ac24c80f10086009c1a683b902e6016c0bc80ca804f01240138042804b00646f58024804f006406b8013092619ac007806d069a06740b5845f09320e74057810d004600740158057006e03c401780410b960a541598045007209fc8b58bb90826009c21e809d15b61fac54a40278032003c086802f0026124c335806d01ae0d340ce8023005601045dc85cb008a00dc02b828d02d6061422f80af02aa007480c8bd500ce13b4070804d029a024c11680db0aa21ba40c8802680830064009800f00da035c0f98499073a02bc02b8155021a0074015803701e200bc0259019013e10ec033804d009e2b7c0208ab2809f01b4026901909da074c1f7814c809b0e1c576404b873a006421e8bb9013a06b2021c01900ae05540178043008f039c0d340438032003c086802f02e20ada020c3c900663dfa01ec4e5017a1512019c033001e17c401b8a66806700cc2f8803b806e) (q (ReplayFast.packedGroup 2 0x14358800d000e299c0058010801b000416540078002008c00e802b005e03c4001800500320ed47888cff1dd23b0417282c100ca0834461872f206e09140408242800b00040788057000a083c0368adb154e2b8c1d592f30f8e1e5c55b8da11529001601b80010a3603c4002800700690016000851b01e2) (ReplayFast.packedGroup 1 0x2480370002008c015805701e2003c00286b10032000c0038a61006a2b4c04b8033140a02cc05a83b500123dba003c057001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34817 : (runProg 6 (evenMask 217) (s34817,get4 s34817 0) p34817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h44 h64 h76 h84 h90 h93 h95 h100 h102 h107 h116 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u76 76),(R (R Z5200 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1925,Z5820,Z1925,Z1925⟩,⟨Z2852,Z7195,Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5351 u26 26) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2164,Z6735,Z2164,Z2164⟩,⟨(R u57 Z3030 57),(R Z7434 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4554 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,Z5442,Z1223,Z1223⟩,⟨Z2429,Z6860,Z2429,Z2429⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u93 Z644 93),(R Z4834 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R Z5714 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,(R Z7012 u44 44),Z2629,Z2629⟩,⟨Z3671,(R Z7833 u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3939 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R (R Z5259 u102 102) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z5859,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,(R Z7249 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z294,(R (R Z4296 u26 26) u90 90),Z294,Z294⟩,⟨(R u30 Z1093 30),(R (R Z5378 u26 26) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2210 u44 44),(R Z6760 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7465,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4627,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1353,Z5484,Z1353,Z1353⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6887,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3446,(R (R Z7733 u28 28) u95 95),Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z4876 u76 76),Z683,Z683⟩,⟨Z1718,(R Z5746 u102 102),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7050,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4023 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,Z5286,Z932,Z932⟩,⟨(R u36 Z2036 36),Z6138,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u116 Z2916 116),Z7275,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4331,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z5394 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6800,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z7542 u44 44),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z497,Z4691,Z497,Z497⟩,⟨Z1427,(R Z5604 u102 102),Z1427,Z1427⟩,⟨(R Z2504 u128 128),Z6912,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3506,(R Z7753 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4944 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1767 36),Z5766,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2748,(R Z7118 u28 28),Z2748,Z2748⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4192 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5321 u26 26) u90 90),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2086 57),Z6618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z7355 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4443,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5410 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u126 Z2380 126),(R (R Z6839 u28 28) u95 95),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z557,(R (R (R Z4786 u26 26) u76 76) u90 90),Z557,Z557⟩,⟨(R Z1574 u29 29),Z5629,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2556,Z6976,Z2556,Z2556⟩,⟨Z3611,(R Z7799 u44 44),Z3611,Z3611⟩⟩,⟨⟨Z771,(R Z5008 u102 102),Z771,Z771⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z5793 u107 107),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u126 Z2813 126),Z7149,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R (R Z5204 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5833,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2856,Z7208,Z2856,Z2856⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4275 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1067 93),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2173,Z6740,Z2173,Z2173⟩,⟨(R u57 Z3034 57),(R (R Z7444 u28 28) u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4594 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1227 84),(R Z5464 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2437,(R Z6865 u44 44),Z2437,Z2437⟩,⟨Z3418,(R Z7698 u95 95),Z3418,Z3418⟩⟩,⟨⟨Z654,(R (R Z4852 u76 76) u102 102),Z654,Z654⟩,⟨(R u1 Z1675 1),(R (R Z5719 u102 102) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z7022,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3677,(R Z7845 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5266 u102 102),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u71 Z2007 71),Z5870,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z7254 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4300 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1108,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1108,Z1108⟩,⟨Z2280,Z6772,Z2280,Z2280⟩,⟨(R Z3120 u128 128),Z7471,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z462,Z4650,Z462,Z462⟩,⟨(R Z1362 u28 28),Z5496,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2481,(R Z6891 u28 28),Z2481,Z2481⟩,⟨Z3470,(R (R Z7738 u28 28) u95 95),Z3470,Z3470⟩⟩,⟨⟨Z691,(R Z4884 u76 76),Z691,Z691⟩,⟨(R u36 Z1725 36),(R Z5751 u102 102),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7077,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4034 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5292,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z2047 36),Z6206,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2928 u128 128),Z7284,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4343,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2325,Z6810,Z2325,Z2325⟩,⟨Z3319,(R Z7557 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z509,Z4711,Z509,Z509⟩,⟨(R u93 Z1490 93),Z5609,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2509 57),Z6926,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,(R Z7760 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4948 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1773 36),Z5779,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2758,(R (R Z7128 u28 28) u95 95),Z2758,Z2758⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4223,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5325 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2102 57),(R Z6698 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),(R (R Z7366 u44 44) u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4467,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R (R Z5414 u26 26) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2393 126),(R Z6843 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3372,(R Z7608 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1606,Z5636,Z1606,Z1606⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6982 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3647,Z7809,Z3647,Z3647⟩⟩,⟨⟨Z779,(R Z5022 u107 107),Z779,Z779⟩,⟨Z1879,(R Z5800 u107 107),Z1879,Z1879⟩,⟨Z2826,Z7158,Z2826,Z2826⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z819 1),(R Z5211 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5849,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2863,Z7220,Z2863,Z2863⟩⟩,⟨⟨Z247,(R (R Z4283 u26 26) u90 90),Z247,Z247⟩,⟨(R u30 Z1078 30),(R (R (R Z5370 u26 26) u90 90) u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2183,(R Z6744 u44 44),Z2183,Z2183⟩,⟨(R u121 Z3055 121),(R (R Z7449 u28 28) u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4607 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5474 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2449 u107 107),(R Z6874 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3427,(R Z7708 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u30 Z660 30),(R Z4865 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1695 65),(R Z5725 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),(R Z7027 u44 44),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z5272,Z897,Z897⟩,⟨(R u71 Z2016 71),Z5978,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2901 u52 52) u54 54),(R Z7262 u95 95),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4307 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1121,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1121,Z1121⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6785,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3211,(R Z7518 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4663,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨Z2487,Z6895,Z2487,Z2487⟩,⟨Z3489,(R Z7743 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u94 94),(R Z4897 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1746,(R Z5755 u107 107),Z1746,Z1746⟩,⟨Z2731,Z7090,Z2731,Z2731⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4058 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z5304,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2076,(R Z6434 u44 44),Z2076,Z2076⟩,⟨(R u57 Z2945 57),Z7314,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4359,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2336,(R Z6814 u44 44),Z2336,Z2336⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R (R Z4735 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5614,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z6940,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,(R Z7767 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),Z4985,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5784,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2767 u125 125),(R (R Z7133 u28 28) u44 44),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4239,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u121 Z2126 121),Z6724,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7388 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4527 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5432 u102 102),Z1210,Z1210⟩,⟨Z2404,(R Z6849 u95 95),Z2404,Z2404⟩,⟨Z3378,(R Z7619 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u30 Z1620 30),Z5643,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2596,(R Z6994 u28 28),Z2596,Z2596⟩,⟨Z3654,Z7818,Z3654,Z3654⟩⟩,⟨⟨Z787,Z5041,Z787,Z787⟩,⟨Z1909,(R Z5809 u107 107),Z1909,Z1909⟩,⟨Z2830,(R Z7167 u44 44),Z2830,Z2830⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3895 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z5218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z5853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z7241,Z2868,Z2868⟩⟩,⟨⟨Z272,(R (R Z4289 u26 26) u90 90),Z272,Z272⟩,⟨(R u30 Z1084 30),(R (R Z5374 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2188,Z6756,Z2188,Z2188⟩,⟨Z3071,(R (R Z7457 u44 44) u95 95),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4618 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5479 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2453 u107 107),(R Z6880 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3437,(R Z7719 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4870 u76 76) u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1703 65),(R Z5737 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),Z7045,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3716⟩⟩,⟨⟨⟨Z35,(R Z4010 u76 76),Z35,Z35⟩,⟨Z909,(R Z5277 u107 107),Z909,Z909⟩,⟨(R u71 Z2022 71),(R Z6014 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2908,(R Z7268 u44 44),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4311 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R (R Z5390 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7527 u28 28) u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4672,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1391,(R (R Z5599 u102 102) u107 107),Z1391,Z1391⟩,⟨Z2495,Z6900,Z2495,Z2495⟩,⟨Z3500,(R Z7748 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z705,(R (R Z4939 u26 26) u90 90),Z705,Z705⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5759 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7100,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4097,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5317 u26 26) u90 90),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z2080 u102 102),(R Z6550 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2949 121),Z7337,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,Z4430,Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2345 u125 125),Z6832,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z545 u107 107),(R Z4774 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1560,(R Z5619 u107 107),Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z6961 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R (R Z7783 u44 44) u95 95),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5003 u102 102) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1822 36),Z5788,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2800 126),Z7145,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3808⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4261 u26 26) u90 90),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1030,(R (R Z5347 u26 26) u90 90),Z1030,Z1030⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6731,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4543 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),Z5437,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2413,Z6856,Z2413,Z2413⟩,⟨Z3385,(R Z7644 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z632,(R Z4810 u76 76),Z632,Z632⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5649,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2605,(R Z7002 u95 95),Z2605,Z2605⟩,⟨Z3663,Z7824,Z3663,Z3663⟩⟩,⟨⟨Z799,(R (R Z5195 u26 26) u90 90),Z799,Z799⟩,⟨(R Z1920 u102 102),(R Z5813 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2838,(R Z7184 u44 44),Z2838,Z2838⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),(R (R Z5201 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1928,Z5821,Z1928,Z1928⟩,⟨Z2853,Z7197,Z2853,Z2853⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1058 93),(R (R (R Z5363 u26 26) u90 90) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2166,Z6737,Z2166,Z2166⟩,⟨(R u57 Z3031 57),Z7436,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,Z4575,Z387,Z387⟩,⟨Z1224,(R (R Z5455 u102 102) u107 107),Z1224,Z1224⟩,⟨Z2430,Z6862,Z2430,Z2430⟩,⟨Z3413,(R Z7690 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z647,(R Z4836 u76 76),Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5715 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z7017,Z2632,Z2632⟩,⟨Z3672,Z7834,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5260 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z5861,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2875,(R Z7250 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4297 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1099 u54 54),(R (R Z5379 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2212 u44 44),Z6761,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u116 Z3105 116),Z7467,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z440,Z4635,Z440,Z440⟩,⟨Z1355,Z5489,Z1355,Z1355⟩,⟨(R (R Z2478 u46 46) u64 64),Z6888,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3447,(R (R Z7734 u28 28) u95 95),Z3447,Z3447⟩⟩,⟨⟨Z685,(R Z4877 u76 76),Z685,Z685⟩,⟨Z1720,(R Z5748 u102 102),Z1720,Z1720⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7072 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4026 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z5289,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z2041 36),Z6142,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u116 Z2917 116),(R Z7279 u44 44),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4334 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5395 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6801,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7543,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z499,Z4692,Z499,Z499⟩,⟨(R u84 Z1429 84),(R Z5605 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2505 u128 128),(R Z6913 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3519,(R Z7754 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4945 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1768 36),Z5776,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2749,Z7120,Z2749,Z2749⟩,Z3778⟩⟩,⟨⟨⟨Z88,(R Z4211 u102 102),Z88,Z88⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5322 u26 26) u90 90),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2089 57),Z6634,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R Z7357 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4455,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1186,(R (R Z5411 u26 26) u90 90),Z1186,Z1186⟩,⟨(R u126 Z2384 126),(R Z6840 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,(R (R Z7601 u44 44) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1577 u29 29),Z5630,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2560,(R Z6978 u44 44),Z2560,Z2560⟩,⟨Z3613,Z7800,Z3613,Z3613⟩⟩,⟨⟨Z774,(R Z5011 u102 102),Z774,Z774⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7153,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R (R Z5205 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1947 u54 54),Z5836,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2859,Z7210,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4277 u26 26) u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1072,Z1072⟩,⟨Z2175,Z6741,Z2175,Z2175⟩,⟨(R u121 Z3045 121),(R Z7445 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4595 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,Z5470,Z1228,Z1228⟩,⟨Z2441,Z6866,Z2441,Z2441⟩,⟨Z3422,(R (R Z7701 u44 44) u95 95),Z3422,Z3422⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4853 u76 76) u102 102),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1689 65),(R (R Z5721 u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),(R Z7023 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3691,Z7847,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3982 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z5268 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2010 71),Z5871,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R Z7256 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4303 u26 26) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1112,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1112,Z1112⟩,⟨(R (R Z2289 u100 100) u107 107),Z6774,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u126 Z3204 126),(R Z7479 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z465 u26 26),Z4654,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1363 u28 28),Z5498,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2482,(R Z6892 u95 95),Z2482,Z2482⟩,⟨Z3471,(R (R Z7740 u28 28) u95 95),Z3471,Z3471⟩⟩,⟨⟨Z693,(R Z4886 u76 76),Z693,Z693⟩,⟨(R u36 Z1726 36),(R Z5752 u102 102),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7078 u44 44),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4038 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,Z5295,Z943,Z943⟩,⟨(R u36 Z2049 36),(R Z6386 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z2939 57),(R Z7287 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4350,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R Z5399 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2330,Z6811,Z2330,Z2330⟩,⟨Z3321,Z7558,Z3321,Z3321⟩⟩,⟨⟨Z512,Z4726,Z512,Z512⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5610,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2512 57),(R Z6928 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7762 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4949 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z5780,Z1791,Z1791⟩,⟨Z2761,(R Z7129 u28 28),Z2761,Z2761⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4227,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5326 u26 26) u90 90),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2115 121),Z6713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2963 121),(R Z7367 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4518 u102 102) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u20 20),(R (R Z5415 u26 26) u90 90),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2396 u102 102),(R (R Z6844 u28 28) u44 44),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3373,Z7609,Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R (R Z4792 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨(R u30 Z1608 30),Z5637,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6986,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7811,Z3649,Z3649⟩⟩,⟨⟨Z780,(R Z5026 u107 107),Z780,Z780⟩,⟨Z1893,(R Z5804 u107 107),Z1893,Z1893⟩,⟨Z2827,(R Z7159 u44 44),Z2827,Z2827⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5212,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨Z2864,Z7222,Z2864,Z2864⟩⟩,⟨⟨Z268,(R (R Z4285 u26 26) u90 90),Z268,Z268⟩,⟨Z1079,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1079,Z1079⟩,⟨Z2185,Z6745,Z2185,Z2185⟩,⟨(R u121 Z3057 121),(R Z7450 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4610 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5475 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2450 u107 107),Z6875,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3428,Z7709,Z3428,Z3428⟩⟩,⟨⟨Z663,(R Z4866 u76 76),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5734 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R Z7031 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3998 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5273,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2018 71),(R Z5990 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7265,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4308 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5387 u26 26) u90 90) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6786,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3231,(R Z7523 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z488 u76 76),Z4666,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1388 u95 95),Z5505,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2489,Z6896,Z2489,Z2489⟩,⟨Z3491,(R (R Z7744 u28 28) u44 44),Z3491,Z3491⟩⟩,⟨⟨(R Z702 u94 94),(R Z4899 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,(R Z5756 u107 107),Z1758,Z1758⟩,⟨Z2735,(R Z7091 u44 44),Z2735,Z2735⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4059 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5308,Z969,Z969⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6518 u44 44),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z2946 57),(R Z7316 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4362,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2339,Z6821,Z2339,Z2339⟩,⟨Z3327,(R (R Z7588 u28 28) u95 95),Z3327,Z3327⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4746 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5615,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2535 121),(R Z6942 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7769 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),Z4986,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5785,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2769 u125 125),(R Z7134 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5344 u26 26) u90 90),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u121 Z2128 121),Z6725,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7394 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4531 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,Z5433,Z1212,Z1212⟩,⟨Z2407,(R Z6850 u95 95),Z2407,Z2407⟩,⟨Z3380,(R Z7623 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1649,Z5644,Z1649,Z1649⟩,⟨(R u116 Z2598 116),(R Z6995 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,(R Z7819 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z788,Z5043,Z788,Z788⟩,⟨Z1911,(R Z5810 u107 107),Z1911,Z1911⟩,⟨Z2833,(R Z7169 u44 44),Z2833,Z2833⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5219,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),Z5854,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z7243,Z2869,Z2869⟩⟩,⟨⟨Z285,(R (R Z4291 u26 26) u90 90),Z285,Z285⟩,⟨(R u30 Z1087 30),(R (R Z5375 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2204,Z6757,Z2204,Z2204⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7461,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4619 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5481,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨Z3441,Z7720,Z3441,Z3441⟩⟩,⟨⟨Z679,(R (R Z4873 u76 76) u107 107),Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z5740 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2694 116),Z7046,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4014 u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u90 90),(R Z5279 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2023 71),Z6018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2910 116),Z7269,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4318,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R (R Z5391 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2313,(R Z6796 u28 28),Z2313,Z2313⟩,⟨Z3254,(R (R Z7535 u44 44) u95 95),Z3254,Z3254⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4676,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1392 u95 95),(R Z5600 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2498,(R Z6907 u28 28),Z2498,Z2498⟩,⟨Z3501,(R Z7749 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),(R Z5760 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7102,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2081 u100 100),(R (R Z6554 u28 28) u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2951 121),Z7347,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4431,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5407 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2346 u125 125),Z6833,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4780 u76 76),Z547,Z547⟩,⟨Z1563,(R Z5621 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2544 121),Z6964,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3606,(R (R Z7787 u44 44) u95 95),Z3606,Z3606⟩⟩,⟨⟨Z758,(R Z5004 u102 102),Z758,Z758⟩,⟨(R u36 Z1825 36),(R Z5789 u107 107),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2803 126),Z7146,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4262 u26 26) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1044 u29 29),(R (R Z5348 u26 26) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6732,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7415,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4549 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),Z5438,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2420,Z6857,Z2420,Z2420⟩,⟨Z3386,Z7660,Z3386,Z3386⟩⟩,⟨⟨(R u93 Z635 93),(R Z4828 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5709 u102 102),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2611,(R Z7003 u95 95),Z2611,Z2611⟩,⟨Z3665,Z7826,Z3665,Z3665⟩⟩,⟨⟨Z800,(R (R (R Z5197 u26 26) u90 90) u102 102),Z800,Z800⟩,⟨(R Z1921 u102 102),(R Z5815 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2848,Z7185,Z2848,Z2848⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,(R (R Z5202 u26 26) u90 90),Z808,Z808⟩,⟨Z1931,Z5825,Z1931,Z1931⟩,⟨Z2854,(R Z7198 u44 44),Z2854,Z2854⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4273 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2167,(R Z6738 u28 28),Z2167,Z2167⟩,⟨(R u57 Z3032 57),Z7437,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4585,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1225 84),(R Z5458 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2431,Z6863,Z2431,Z2431⟩,⟨Z3415,(R Z7692 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z652,(R Z4837 u76 76),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5716 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,(R Z7018 u44 44),Z2633,Z2633⟩,⟨Z3674,(R Z7837 u44 44),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5261 u102 102),Z859,Z859⟩,⟨(R u7 Z1996 7),Z5865,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2876,(R Z7252 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4298 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1105,(R (R Z5380 u26 26) u90 90),Z1105,Z1105⟩,⟨(R Z2213 u44 44),(R Z6769 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u116 Z3106 116),Z7469,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z453,Z4639,Z453,Z453⟩,⟨Z1358,Z5493,Z1358,Z1358⟩,⟨(R (R Z2479 u44 44) u64 64),Z6889,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3449,(R (R Z7736 u28 28) u95 95),Z3449,Z3449⟩⟩,⟨⟨Z687,(R Z4878 u76 76),Z687,Z687⟩,⟨(R u36 Z1723 36),(R Z5749 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2703 116),Z7074,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5290,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z2042 36),(R Z6154 u44 44),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2920,Z7280,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z324 71),Z4338,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z5396 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2321 u61 61),(R Z6802 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7547,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z500,Z4702,Z500,Z500⟩,⟨(R u84 Z1438 84),(R Z5606 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2506 u128 128),Z6920,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3521,(R (R Z7755 u28 28) u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4946 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1770 36),Z5777,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2755,Z7123,Z2755,Z2755⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4215,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5323 u26 26) u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),(R Z6638 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R (R Z7358 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4459,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R (R Z5412 u26 26) u90 90),Z1197,Z1197⟩,⟨(R u126 Z2386 126),(R Z6841 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z7605,Z3355,Z3355⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1578,Z5632,Z1578,Z1578⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6979,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,(R Z7804 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z776,Z5018,Z776,Z776⟩,⟨Z1873,(R Z5797 u107 107),Z1873,Z1873⟩,⟨(R Z2821 u102 102),(R Z7154 u44 44),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5206 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5837,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2860,(R Z7211 u44 44),Z2860,Z2860⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1076,Z1076⟩,⟨Z2177,Z6742,Z2177,Z2177⟩,⟨(R u121 Z3046 121),(R Z7446 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4599 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1232,Z5471,Z1232,Z1232⟩,⟨Z2443,Z6868,Z2443,Z2443⟩,⟨Z3424,Z7705,Z3424,Z3424⟩⟩,⟨⟨Z657,(R (R Z4856 u76 76) u102 102),Z657,Z657⟩,⟨(R u65 Z1692 65),(R (R Z5722 u102 102) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),Z7024,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),Z5269,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2012 71),Z5958,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7258 u95 95),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4304 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1114,Z1114⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6775 u44 44),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u126 Z3207 126),(R Z7491 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z473,Z4659,Z473,Z473⟩,⟨(R Z1364 u28 28),Z5501,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2484,Z6893,Z2484,Z2484⟩,⟨Z3472,(R Z7741 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z696,(R Z4888 u76 76),Z696,Z696⟩,⟨Z1729,(R Z5753 u107 107),Z1729,Z1729⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7079,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4042 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5298,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2054,(R Z6410 u28 28),Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z7300,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4355,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5400 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2332,Z6812,Z2332,Z2332⟩,⟨Z3323,(R Z7561 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z514,Z4727,Z514,Z514⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5612,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2515 57),(R Z6936 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R (R Z7763 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4950 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5782,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2764,(R Z7130 u28 28),Z2764,Z2764⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4231,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2117 121),(R Z6721 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7373 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4523 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1207 u20 20),(R (R Z5416 u26 26) u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2401,(R Z6845 u28 28),Z2401,Z2401⟩,⟨Z3375,Z7613,Z3375,Z3375⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u30 Z1609 30),Z5638,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6988 u44 44),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7812 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z782,(R Z5027 u107 107),Z782,Z782⟩,⟨Z1894,(R Z5806 u107 107),Z1894,Z1894⟩,⟨Z2828,(R Z7163 u44 44),Z2828,Z2828⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z5213 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),Z5851,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,(R Z7223 u44 44),Z2865,Z2865⟩⟩,⟨⟨Z269,(R (R Z4287 u26 26) u90 90),Z269,Z269⟩,⟨(R u30 Z1081 30),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2186,Z6749,Z2186,Z2186⟩,⟨(R u121 Z3059 121),(R Z7452 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4611 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5476 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2451,Z6877,Z2451,Z2451⟩,⟨Z3430,Z7713,Z3430,Z3430⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4868 u76 76) u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1700 65),(R Z5735 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),Z7035,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4005 u76 76) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5275,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2019 71),Z6002,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7266,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4309 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6788,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7524 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4667,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1389 u95 95),Z5507,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2491,(R Z6897 u44 44),Z2491,Z2491⟩,⟨Z3495,(R Z7745 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4921 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5757 u107 107),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2738,(R Z7097 u28 28),Z2738,Z2738⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4060 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),(R (R Z5314 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6538 u28 28),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4365,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z5404 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2342 u125 125),Z6822,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4750 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5616,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2538 121),Z6951,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R (R Z7772 u44 44) u95 95),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),Z4989,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),Z5786,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2770 u125 125),(R Z7140 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨Z141,Z4251,Z141,Z141⟩,⟨(R u84 Z1017 84),(R (R Z5345 u26 26) u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2131 u107 107),Z6726,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3018,(R Z7401 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),(R Z4539 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),(R Z5434 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2409,(R Z6851 u95 95),Z2409,Z2409⟩,⟨Z3382,(R Z7627 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z629,(R (R (R Z4797 u26 26) u76 76) u90 90),Z629,Z629⟩,⟨(R (R Z1653 u94 94) u95 95),Z5646,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u116 Z2599 116),(R Z6996 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3658,Z7820,Z3658,Z3658⟩⟩,⟨⟨Z794,Z5044,Z794,Z794⟩,⟨Z1914,(R Z5811 u107 107),Z1914,Z1914⟩,⟨Z2834,(R Z7179 u95 95),Z2834,Z2834⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3915,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z5237,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z5856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,(R Z7244 u44 44),Z2872,Z2872⟩⟩,⟨⟨Z287,(R (R Z4292 u26 26) u90 90),Z287,Z287⟩,⟨Z1088,(R (R Z5376 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7463,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨Z2463,Z6885,Z2463,Z2463⟩,⟨Z3443,(R Z7723 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z680,(R (R Z4874 u76 76) u107 107),Z680,Z680⟩,⟨Z1712,(R Z5741 u102 102),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7048,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4018 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5281 u107 107),Z917,Z917⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨(R u116 Z2911 116),Z7273,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4326 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R Z5392 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R Z2316 u46 46) u61 61),Z6798,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7539,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z493,Z4679,Z493,Z493⟩,⟨(R Z1393 u95 95),(R Z5601 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2501 u128 128),Z6910,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3503,(R (R Z7750 u28 28) u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4942 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),Z5761,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7103 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4189 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5319 u26 26) u90 90),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6602,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2952 121),(R Z7349 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4439,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5408 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u125 125),Z6834,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3341,(R (R Z7593 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4781 u76 76),Z548,Z548⟩,⟨Z1571,Z5626,Z1571,Z1571⟩,⟨(R u121 Z2550 121),Z6968,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3609,(R (R Z7791 u44 44) u95 95),Z3609,Z3609⟩⟩,⟨⟨Z765,(R Z5005 u102 102),Z765,Z765⟩,⟨(R u36 Z1831 36),(R Z5790 u107 107),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2807 126),Z7147,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4263 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,(R (R Z5349 u26 26) u90 90),Z1046,Z1046⟩,⟨(R (R Z2161 u46 46) u58 58),Z6733,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z7416,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4551 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),Z5439,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2425,Z6858,Z2425,Z2425⟩,⟨Z3388,Z7662,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z637 93),(R Z4832 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5710 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,Z7009,Z2613,Z2613⟩,⟨Z3668,(R Z7827 u44 44),Z3668,Z3668⟩⟩,⟨⟨Z804,(R (R Z5198 u26 26) u90 90),Z804,Z804⟩,⟨(R Z1922 u102 102),(R Z5816 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2850,(R Z7192 u28 28),Z2850,Z2850⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R (R Z5203 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1937,Z5831,Z1937,Z1937⟩,⟨Z2855,(R Z7205 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1064 93),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2171,(R Z6739 u95 95),Z2171,Z2171⟩,⟨(R u57 Z3033 57),(R Z7440 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4590 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1226 84),(R Z5463 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2435,Z6864,Z2435,Z2435⟩,⟨Z3417,(R (R Z7693 u28 28) u44 44),Z3417,Z3417⟩⟩,⟨⟨Z653,(R (R Z4849 u76 76) u102 102),Z653,Z653⟩,⟨(R u1 Z1674 1),(R (R Z5718 u102 102) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),Z7019,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3675,(R Z7843 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3973 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5265 u102 102),Z864,Z864⟩,⟨(R u7 Z1997 7),Z5868,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2877,(R (R Z7253 u28 28) u44 44),Z2877,Z2877⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4299 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1106,(R (R Z5381 u26 26) u90 90),Z1106,Z1106⟩,⟨(R Z2214 u44 44),Z6771,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u116 Z3117 116),(R Z7470 u44 44),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z461 u26 26),Z4647,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1361,Z5494,Z1361,Z1361⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6890,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3469,(R (R (R Z7737 u28 28) u44 44) u95 95),Z3469,Z3469⟩⟩,⟨⟨Z689,(R Z4882 u76 76),Z689,Z689⟩,⟨(R u36 Z1724 36),(R Z5750 u102 102),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7075,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z5291,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2044,Z6202,Z2044,Z2044⟩,⟨(R u116 Z2923 116),(R Z7283 u44 44),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4342,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5397 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2323,(R Z6808 u28 28),Z2323,Z2323⟩,⟨Z3317,(R Z7548 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z503,Z4706,Z503,Z503⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5608 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,⟨Z3524,(R (R Z7759 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4947 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1771 36),Z5778,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2757,(R Z7124 u44 44),Z2757,Z2757⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5324 u26 26) u90 90),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z2099 57),(R Z6674 u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7365 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4462,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R (R Z5413 u26 26) u90 90),Z1198,Z1198⟩,⟨(R u126 Z2390 126),(R Z6842 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3357,Z7607,Z3357,Z3357⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1579 u29 29),Z5633,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6981,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7808 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z777,Z5020,Z777,Z777⟩,⟨Z1876,(R Z5799 u107 107),Z1876,Z1876⟩,⟨Z2825,Z7155,Z2825,Z2825⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5207 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5846,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2862,(R Z7217 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4281 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R (R (R Z5369 u26 26) u90 90) u102 102),Z1077,Z1077⟩,⟨Z2180,Z6743,Z2180,Z2180⟩,⟨(R u121 Z3048 121),(R Z7448 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4600 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R Z5473 u107 107),Z1235,Z1235⟩,⟨(R Z2448 u107 107),Z6869,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3425,Z7707,Z3425,Z3425⟩⟩,⟨⟨(R u30 Z658 30),(R Z4862 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1694 65),(R (R Z5724 u102 102) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),Z7026,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z5270,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2013 71),Z5962,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7261 u44 44) u95 95),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4305 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1118,Z1118⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6783 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7508 u44 44),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z484,Z4662,Z484,Z484⟩,⟨(R Z1366 u28 28),Z5502,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2485,Z6894,Z2485,Z2485⟩,⟨Z3488,(R Z7742 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z699 u94 94),(R Z4891 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1732,(R Z5754 u107 107),Z1732,Z1732⟩,⟨Z2719,(R Z7085 u28 28),Z2719,Z2719⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5300,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2064,Z6422,Z2064,Z2064⟩,⟨(R u57 Z2941 57),Z7301,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4358,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2334,Z6813,Z2334,Z2334⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z515,Z4728,Z515,Z515⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5613,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R u57 Z2516 57),Z6939,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R (R Z7765 u28 28) u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4951 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1814 u100 100),Z5783,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2766 u125 125),(R Z7132 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4238,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5342 u26 26) u90 90),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u121 Z2119 121),Z6723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7379 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4526 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R Z5417 u26 26) u90 90),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2402,(R Z6847 u28 28),Z2402,Z2402⟩,⟨Z3376,(R Z7614 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z621,(R (R (R Z4794 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨Z1614,Z5640,Z1614,Z1614⟩,⟨(R u116 Z2589 116),(R Z6993 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3653,(R Z7814 u44 44),Z3653,Z3653⟩⟩,⟨⟨Z783,Z5037,Z783,Z783⟩,⟨Z1897,(R Z5808 u107 107),Z1897,Z1897⟩,⟨Z2829,Z7164,Z2829,Z2829⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),Z5216,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),Z5852,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,(R Z7238 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z270,(R (R Z4288 u26 26) u90 90),Z270,Z270⟩,⟨Z1082,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨Z2187,(R Z6754 u28 28),Z2187,Z2187⟩,⟨(R Z3069 u107 107),(R Z7454 u95 95),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4614 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5478 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2452 u107 107),(R Z6878 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3434,(R Z7714 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4869 u76 76) u107 107),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1701 65),(R Z5736 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R Z7043 u28 28),Z2665,Z2665⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z5276,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2021 71),Z6010,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2905 116),Z7267,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4310 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2295,(R Z6789 u44 44),Z2295,Z2295⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7526 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4671,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),(R Z5598 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2493,Z6898,Z2493,Z2493⟩,⟨Z3498,(R Z7747 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4937 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5758 u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7099,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4078 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5316 u26 26) u90 90) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6542 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7328 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4427 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z5405 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2344 u125 125),Z6831,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3335,(R Z7590 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5617 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2541 121),(R Z6955 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z7778 u44 44) u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z746 71),Z4990,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1819 36),Z5787,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2771 u125 125),(R (R Z7141 u44 44) u95 95),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4255 u26 26) u90 90),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1023,(R (R Z5346 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2136,(R Z6727 u44 44),Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z7407 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4542 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1217,Z5436,Z1217,Z1217⟩,⟨Z2411,(R (R Z6852 u44 44) u95 95),Z2411,Z2411⟩,⟨Z3384,(R Z7639 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5648,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2602 116),(R (R Z6997 u28 28) u44 44),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3661,(R Z7823 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z798,(R (R Z5193 u26 26) u90 90),Z798,Z798⟩,⟨(R Z1919 u102 102),(R Z5812 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2836,Z7181,Z2836,Z2836⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3931 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5258 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z5857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2873,(R (R Z7248 u28 28) u95 95),Z2873,Z2873⟩⟩,⟨⟨Z290,(R (R Z4295 u26 26) u90 90),Z290,Z290⟩,⟨(R u30 Z1090 30),(R (R Z5377 u26 26) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2209,Z6759,Z2209,Z2209⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7464 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4626,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z5483,Z1352,Z1352⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6886,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3445,(R Z7727 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z682,(R (R Z4875 u76 76) u107 107),Z682,Z682⟩,⟨(R u36 Z1715 36),(R Z5742 u102 102),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u116 Z2697 116),(R Z7049 u44 44),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4022 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R Z5282 u107 107),Z928,Z928⟩,⟨(R u36 Z2035 36),(R Z6086 u44 44),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2914,(R Z7274 u44 44),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z320 71),(R Z4327 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z5393 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6799,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7541,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z496,Z4686,Z496,Z496⟩,⟨(R u84 Z1425 84),(R Z5602 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2503 u128 128),Z6911,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5765,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z2745 u61 61),Z7106,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4191 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R (R Z5320 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,(R Z6614 u44 44),Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z7354 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4440,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1177 u95 95),(R (R Z5409 u26 26) u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u126 Z2377 126),(R Z6835 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z551,(R (R (R Z4784 u26 26) u76 76) u90 90),Z551,Z551⟩,⟨Z1572,Z5627,Z1572,Z1572⟩,⟨(R u121 Z2551 121),(R Z6973 u95 95),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3610,Z7798,Z3610,Z3610⟩⟩,⟨⟨Z770,(R Z5006 u102 102),Z770,Z770⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5791 u107 107),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u126 Z2809 126),(R Z7148 u44 44),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3824⟩⟩,⟨⟨⟨Z194,(R (R (R Z4269 u26 26) u90 90) u102 102),Z194,Z194⟩,⟨(R u93 Z1051 93),(R (R Z5350 u26 26) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6734,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3029 57),(R Z7419 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4552 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5440,Z1222,Z1222⟩,⟨Z2426,(R Z6859 u44 44),Z2426,Z2426⟩,⟨Z3390,Z7668,Z3390,Z3390⟩⟩,⟨⟨(R u93 Z641 93),(R Z4833 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,(R Z5713 u102 102),Z1659,Z1659⟩,⟨Z2626,Z7011,Z2626,Z2626⟩,⟨Z3670,(R Z7829 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1923,Z5818,Z1923,Z1923⟩,⟨Z2851,Z7194,Z2851,Z2851⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34817 ok34817)
