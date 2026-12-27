import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30256 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053936877918584843) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 9150638997438796218412) (lf 12282290339) (lf 12282290339)) (node (lf 1513262256791076880) (lf 8781316788803793485836) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 811059)) (node (node (lf 112710479126669) (lf 9150287705672744402968) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369121227842879504) (lf 8633995060882726027318) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571270) (lf 8191264177221939052564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 210014640652382)) (node (node (lf 99516071190661) (lf 8486484142194890063896) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499311) (lf 8486466160781729382484) (lf 1499311) (lf 1499311)) (lf 1826911) (lf 3424565)) (node (node (lf 1279055281468424212) (lf 8634085118581622439964) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 118760544960648) (lf 137998776008726) (lf 118760544960648) (lf 118760544960648)) (lf 127008828350631) (lf 3178857))) (node (node (node (lf 1335443) (lf 1026919677798285323) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8486340042399976734772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 747674510937079820) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 385055) (lf 7822230218754297856024) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 8412697182392592056374) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769369) (lf 7969876230037792391194) (lf 66526963769369) (lf 66526963769369)) (lf 3260681)) (node (node (lf 84022336846697872777953286) (lf 7895981168451274506268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8338874188302428700867) (lf 8412697199984778100822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1585320401457315920) (lf 3211591)) (node (node (lf 15100780697) (lf 8633886968994110799916) (lf 15100780697) (lf 15100780697)) (node (lf 1053962173263995074) (lf 137999849750566) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 61030076801099) (lf 3424627))) (node (node (node (lf 13221601413) (lf 1035944469373550599) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8634031088580233429044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 909804097522712588) (lf 1744981) (lf 1744981)) (lf 974951)) (node (node (lf 9731940489) (lf 8633895965198249279512) (lf 9731940489) (lf 9731940489)) (node (lf 3691307031) (lf 8412670162993851039802) (lf 3691307031) (lf 3691307031)) (node (lf 16711884953) (lf 7969903274725300846660) (lf 16711884953) (lf 16711884953)) (lf 3375385)) (node (node (lf 48929945346057) (lf 8633886960198017777692) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377247941) (lf 9150593986731289870426) (lf 125908377247941) (lf 125908377247941)) (lf 15772459235) (lf 3211601)) (node (node (lf 11476983971) (lf 7822338316140471222316) (lf 11476983971) (lf 11476983971)) (node (lf 130305886871749) (lf 1103490773510832196) (lf 130305886871749) (lf 130305886871749)) (lf 1941739) (lf 3473789))) (node (node (node (lf 1188963496369373188) (lf 1053967664244621323) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129753983303820) (lf 9150593965840568942644) (lf 129753983303820) (lf 129753983303820)) (node (lf 52232775720983) (lf 7231889370199221420052) (lf 52232775720983) (lf 52232775720983)) (lf 8121032793)) (node (node (lf 12013756563) (lf 8633995044390051610648) (lf 12013756563) (lf 12013756563)) (node (lf 1414163272303001642) (lf 9150539935839179931724) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 9224371956933029675210) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 8633995046589074866204) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023044291) (lf 137997836484616) (lf 127008023044291) (lf 127008023044291)) (lf 1099008066820260036) (lf 3473755)) (node (node (lf 11611185285) (lf 8265105209906579554348) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (lf 16040943791) (lf 1053925882802143243)))) (node (node (node (node (lf 286727) (lf 819754097288069172) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 8043600170231632674868) (lf 15503646887) (lf 15503646887)) (node (lf 14027448525) (lf 7674521151578461880332) (lf 14027448525) (lf 14027448525)) (lf 2056437)) (node (node (lf 112711552966797) (lf 7527046284777389129752) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 8265096208204882935862) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 8781623037976501747732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 210014640652382)) (node (node (lf 117108525670533) (lf 8634085116382599184408) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (lf 6376087639) (lf 3227961)) (node (node (lf 10537361557) (lf 9150611967044938924060) (lf 10537361557) (lf 10537361557)) (node (lf 58829979623499) (lf 1103475377529241626) (lf 58829979623499) (lf 58829979623499)) (lf 135805189808295) (lf 3391851))) (node (node (node (lf 1089541) (lf 1116991672695062580) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 7896125296833490157620) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933395) (lf 7674611223571009454092) (lf 5704933395) (lf 5704933395)) (lf 958565)) (node (node (lf 1187975) (lf 8412526029114077249560) (lf 1187975) (lf 1187975)) (node (lf 3557187605) (lf 8486511180285328752694) (lf 3557187605) (lf 3557187605)) (node (lf 119311441764505) (lf 765702103586127908) (lf 119311441764505) (lf 119311441764505)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 8486276978811053899804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953868503918561476612) (lf 8412724221582542372950) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 193520556769360) (lf 3342663)) (node (node (lf 1253521) (lf 7896026213243641315372) (lf 1253521) (lf 1253521)) (node (lf 44535388921869) (lf 1130517866820010022) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545428901930) (lf 3375481))) (node (node (node (lf 73735) (lf 1035945568885194763) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 999876090070286348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 7986798647)) (node (node (lf 14026940553) (lf 7896044216647034552344) (lf 14026940553) (lf 14026940553)) (node (lf 16577388695) (lf 8412679170193105797178) (lf 16577388695) (lf 16577388695)) (node (lf 50033349713947) (lf 1071975465952804952) (lf 50033349713947) (lf 50033349713947)) (lf 3277083)) (node (node (lf 5972893705) (lf 7822239228152575868956) (lf 5972893705) (lf 5972893705)) (node (lf 8412670172895966150788) (lf 9150639022727563657306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15504007363) (lf 3391829)) (node (node (lf 15235113123) (lf 8412634126500250615852) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 1130525566220091472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941733) (lf 3383707))) (node (node (node (lf 1253513) (lf 6346382606463792283672) (lf 1253513) (lf 1253513)) (node (lf 3288719399) (lf 8634112153373526245428) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 882786895388868628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708437720)) (node (node (lf 29139004465171) (lf 8265096191712208519192) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824107) (lf 9150548943038434689100) (lf 12550824107) (lf 12550824107)) (lf 9224371956382669815962) (lf 3309867)) (node (node (lf 120407060603027) (lf 8265096193911231774748) (lf 120407060603027) (lf 120407060603027)) (node (lf 14564253893) (lf 666609718516678668) (lf 14564253893) (lf 14564253893)) (lf 1099008066820014244) (lf 3408225)) (node (node (lf 15369281669) (lf 8265123224305089069100) (lf 15369281669) (lf 15369281669)) (node (lf 14027448523) (lf 5682263784414951669772) (lf 14027448523) (lf 14027448523)) (lf 131407411994799) (lf 1035913683047514123)))) (node (node (node (node (lf 548899) (lf 954862086109429812) (lf 548899) (lf 548899)) (node (lf 1360036) (lf 8633895980591412068404) (lf 1360036) (lf 1360036)) (node (lf 15101206733) (lf 7305604284502109274124) (lf 15101206733) (lf 15101206733)) (lf 2056439)) (node (node (lf 918828892453732493) (lf 8264916047727113371672) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12282405043) (lf 9150539923744552026166) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 7674728322658879438870) (lf 66526426882133) (lf 66526426882133)) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 8634112137980363456536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 13624713411) (lf 9150593983432754987092) (lf 13624713411) (lf 13624713411)) (lf 122610245099727) (lf 3440955)) (node (node (lf 10537312397) (lf 6862999537914772619308) (lf 10537312397) (lf 10537312397)) (node (lf 129206509478091) (lf 1130512368456482842) (lf 129206509478091) (lf 129206509478091)) (lf 1108012517094375590) (lf 3539307))) (node (node (node (lf 4630683653) (lf 1053944576446644282) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 8486421107193269551156) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 909804095509233676) (lf 14295916739) (lf 14295916739)) (lf 2007269)) (node (node (lf 1695879) (lf 6863008534118911098904) (lf 1695879) (lf 1695879)) (node (lf 33538661720085) (lf 9150611981338590085174) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384921) (lf 972870983906361386) (lf 14564384921) (lf 14564384921)) (lf 3260687)) (node (node (lf 819738705199775878) (lf 6862999529118679597084) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 117111747289283) (lf 8486529212276024311894) (lf 117111747289283) (lf 117111747289283)) (lf 1013431976714764496) (lf 3342667)) (node (node (lf 1335331) (lf 8486322023603420708908) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 1130514568553513002) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 131407411962059) (lf 3473785))) (node (node (node (lf 1122439) (lf 1035947767908483083) (lf 1122439) (lf 1122439)) (node (lf 33538124849165) (lf 8265123228703135580212) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311307415701) (lf 8191048004439824875540) (lf 119311307415701) (lf 119311307415701)) (lf 16712130743)) (node (node (lf 3422773267) (lf 8633913979596758794264) (lf 3422773267) (lf 3422773267)) (node (lf 8120623157) (lf 8486511182484352008250) (lf 8120623157) (lf 8120623157)) (lf 1558295504352788506) (lf 3473693)) (node (node (lf 14563877015) (lf 8486322014807327686684) (lf 14563877015) (lf 14563877015)) (node (lf 12027736550504384708614) (lf 9150621011627589025888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1876069) (lf 3539285)) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898083468) (lf 7453115184498247565320) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676909) (lf 3506559))) (node (node (node (lf 614411) (lf 7526974227183351070744) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 7822257256844736544822) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 81370840170516) (lf 119311441649815) (lf 119311441649815)) (lf 2056379)) (node (node (lf 46732801187861) (lf 8043744270026546003992) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 8486529206778466173004) (lf 4094124085) (lf 4094124085)) (lf 14832853149) (lf 3522861)) (node (node (lf 119857237680274) (lf 9150539909450900865052) (lf 119857237680274) (lf 119857237680274)) (node (lf 14564253833) (lf 1103466580496564236) (lf 14564253833) (lf 14564253833)) (lf 61029942616103) (lf 3539297)) (node (node (lf 8412526040113556504708) (lf 9150566939844758159404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198023) (lf 666609713886167052) (lf 13893198023) (lf 13893198023)) (lf 1949932) (lf 918828887084204043)))) (node (node (node (node (lf 1597573) (lf 981883680853491723) (lf 1597573) (lf 1597573)) (node (lf 1343624) (lf 7896044232040197341236) (lf 1343624) (lf 1343624)) (node (lf 1843409) (lf 7453223273088327909388) (lf 1843409) (lf 1843409)) (lf 2056419)) (node (node (lf 385041) (lf 9150359763266782461976) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 8486466144289054965814) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 972859989864153110) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 7822230220957885309060) (lf 6715389547731715719196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14161600707) (lf 8634112170965712289876) (lf 14161600707) (lf 14161600707)) (lf 123160269340878) (lf 3547567)) (node (node (lf 6375596059) (lf 8043591158634331406380) (lf 6375596059) (lf 6375596059)) (node (lf 129207314768067) (lf 1130525562596212762) (lf 129207314768067) (lf 129207314768067)) (lf 197919140266084) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1053954470104891403) (lf 11074084997) (lf 11074084997)) (node (lf 1053944579064430763) (lf 8043735278220454035508) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14430134419) (lf 7969876222341210996748) (lf 14430134419) (lf 14430134419)) (lf 991351)) (node (node (lf 3288473613) (lf 8043600154838469885976) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751380) (lf 8265060181606887161914) (lf 134152566751380) (lf 134152566751380)) (node (lf 14564368537) (lf 999910174259494960) (lf 14564368537) (lf 14564368537)) (lf 3227927)) (node (node (lf 963870385950048390) (lf 8043591149838238384156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369609413) (lf 9150639020528540401750) (lf 15369609413) (lf 15369609413)) (lf 6778806339) (lf 3457357)) (node (node (lf 11208532131) (lf 7896044227642150830124) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 138001997414448) (lf 114912724082885) (lf 114912724082885)) (lf 9224444023324234498250) (lf 3375485))) (node (node (node (lf 1122313) (lf 1035951066443415563) (lf 1122313) (lf 1122313)) (node (lf 11068316684945203691532) (lf 9150566944242804670516) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9003002017000365523092) (lf 7969732111551181389844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1117028512710705334)) (node (node (lf 14161191059) (lf 8043699234030272217112) (lf 14161191059) (lf 14161191059)) (node (lf 171531867439128) (lf 9150639005135377612858) (lf 171531867439128) (lf 171531867439128)) (lf 122610245066955) (lf 3162407)) (node (node (lf 972861642219094152) (lf 8633913981795782049820) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503777987) (lf 137999045009434) (lf 15503777987) (lf 15503777987)) (lf 13134604255219359170628) (lf 3490135)) (node (node (lf 15369281699) (lf 8486457131592242069548) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 7969660047360073564168) (lf 6376005711) (lf 6376005711)) (lf 7449960495) (lf 954846689523597319))) (node (node (node (lf 80999653353768227677749252) (lf 8264843990133075312664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 7896125297933001785398) (lf 1433767) (lf 1433767)) (node (lf 135804653068487) (lf 882786897804951572) (lf 135804653068487) (lf 135804653068487)) (lf 2056413)) (node (node (lf 117108525670547) (lf 8634040080386325397528) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074909) (lf 9150639015030982262860) (lf 4094074909) (lf 4094074909)) (lf 14832804045) (lf 3309873)) (node (node (lf 15944730714125) (lf 8634040082585348653084) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335753) (lf 1130485979774369812) (lf 14564335753) (lf 14564335753)) (lf 65427854647335) (lf 3457381)) (node (node (lf 10847144912192639614982) (lf 8486529189186280128556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714439) (lf 7674512144379207122956) (lf 16040714439) (lf 16040714439)) (lf 958563) (lf 1008900880973791243))))) (node (node (node (node (node (lf 155653) (lf 1116987273641295879) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 7527091336166825705524) (lf 15503515811) (lf 15503515811)) (node (lf 1513262256791060496) (lf 6272568601973985820684) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 679987)) (node (node (lf 112711552868493) (lf 6641602569237720039448) (lf 112711552868493) (lf 112711552868493)) (node (lf 167129056133136) (lf 9150503894947532996662) (lf 167129056133136) (lf 167129056133136)) (node (lf 8191327264458147414166) (lf 909808495569223700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 25636552814)) (node (node (lf 117108257235077) (lf 9150566928849641881624) (lf 117108257235077) (lf 117108257235077)) (node (lf 12483739822) (lf 8634040113371674230868) (lf 12483739822) (lf 12483739822)) (lf 53332690034775) (lf 3473717)) (node (node (lf 1279055281468424204) (lf 9150593952646429409308) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 118761216065672) (lf 1130525562327777302) (lf 118761216065672) (lf 118761216065672)) (lf 135805726941383) (lf 3228009))) (node (node (node (lf 1597587) (lf 1035926877187244043) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 8633913994989921583156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 7231889365801174908940) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 647199) (lf 7896017195049270280216) (lf 647199) (lf 647199)) (node (lf 6863008549520194945170) (lf 8634058111277509328950) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709622509781) (lf 8191327230915257237530) (lf 123709622509781) (lf 123709622509781)) (lf 3293449)) (node (node (lf 84023517438318590189256710) (lf 8043555121041219354652) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 8486484176279750525014) (lf 1613893) (lf 1613893)) (lf 193520556818520) (lf 3227975)) (node (node (lf 1286289) (lf 9150395803058917769260) (lf 1286289) (lf 1286289)) (node (lf 1053962173398212802) (lf 1103489671985922086) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 61030076604459) (lf 3473779))) (node (node (node (lf 11074183301) (lf 1035944469373550603) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350187) (lf 9150539922645040398388) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734814781461) (lf 8781559983183671934988) (lf 46734814781461) (lf 46734814781461)) (lf 974935)) (node (node (lf 1187981) (lf 9150404799263056248856) (lf 1187981) (lf 1187981)) (node (lf 12282388647) (lf 8486457139288823463994) (lf 12282388647) (lf 12282388647)) (node (lf 9150593986187843240088) (lf 8191327257303536304202) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3424537)) (node (node (lf 5972893719) (lf 9150395794262824747036) (lf 5972893719) (lf 5972893719)) (node (lf 117111747289221) (lf 8634103167064992415834) (lf 117111747289221) (lf 117111747289221)) (lf 15369789635) (lf 3244369)) (node (node (lf 12013854883) (lf 7896125292435443646508) (lf 12013854883) (lf 12013854883)) (node (lf 112713566560397) (lf 134703328591940) (lf 112713566560397) (lf 112713566560397)) (lf 15906726117) (lf 3506557))) (node (node (node (lf 1188963496839159814) (lf 1053968763756265483) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 129753983254668) (lf 8486529193584326639668) (lf 129753983254668) (lf 129753983254668)) (node (lf 48934106488855) (lf 7453250299084138692628) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 14161240211) (lf 9150503878454858579992) (lf 14161240211) (lf 14161240211)) (node (lf 1414163272303001626) (lf 8043744298613848326220) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 9224371956933029675162) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 9150503880653881835548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023109831) (lf 1130517864806744072) (lf 127008023109831) (lf 127008023109831)) (lf 1099008066820260004) (lf 3490139)) (node (node (lf 15369347237) (lf 8412679162496524402732) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 7674755336560062316552) (lf 6375989319) (lf 6375989319)) (lf 16040911055) (lf 774704900767711243)))) (node (node (node (node (lf 286731) (lf 837768490630152203) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 8264961099116549947444) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101206735) (lf 7969669056758351577100) (lf 15101206735) (lf 15101206735)) (lf 2007267)) (node (node (lf 774704907479523460) (lf 7822194189957278826520) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959857203) (lf 8412670160794827784246) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 7969759134248457289750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 117110136348821) (lf 9150593950447406153752) (lf 117110136348821) (lf 117110136348821)) (node (lf 5570601027) (lf 8412724220483030745172) (lf 5570601027) (lf 5570601027)) (lf 123710025195735) (lf 3277113)) (node (node (lf 10537361549) (lf 8634112140179386712092) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 1130496975293464602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1108016365720846534) (lf 3441003))) (node (node (node (lf 1409359877) (lf 1035927976698888203) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 8043699249423435006004) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 7969759128750899150860) (lf 6107619411) (lf 6107619411)) (lf 958549)) (node (node (lf 1433745) (lf 8486313005409049673752) (lf 1433745) (lf 1433745)) (node (lf 4094074917) (lf 8634085132875273601078) (lf 4094074917) (lf 4094074917)) (node (lf 15101272279) (lf 972867685371478052) (lf 15101272279) (lf 15101272279)) (lf 3162383)) (node (node (lf 118207768879251) (lf 8633850931400998748188) (lf 118207768879251) (lf 118207768879251)) (node (lf 11953940561512599404548) (lf 8486511197877514797142) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 123710025179345) (lf 3195211)) (node (node (lf 1843353) (lf 8043600165833586163756) (lf 1843353) (lf 1843353)) (node (lf 42336231399437) (lf 1130525563401519142) (lf 42336231399437) (lf 42336231399437)) (lf 1630361895557480490) (lf 3408249))) (node (node (node (lf 188423) (lf 1053959967663112203) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 8486466143189543338036) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308434414017740820) (lf 6124994653782087483412) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986667575)) (node (node (lf 1712273) (lf 8264979098121896673304) (lf 1712273) (lf 1712273)) (node (lf 135801968320663) (lf 8486466146488078221370) (lf 135801968320663) (lf 135801968320663)) (lf 1558297154224275530) (lf 3293467)) (node (node (lf 10330573011789929414664) (lf 7896026204447548293148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 8486529217773582450784) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3424597)) (node (node (lf 8338730055520019054755) (lf 8486421102795223040044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 5460866824533992112136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941709) (lf 3408255))) (node (node (node (lf 106507) (lf 6641530511643681980440) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 9150620987438333214772) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 909808493555744788) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712106200)) (node (node (lf 29139004497941) (lf 8412670144302153367576) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824091) (lf 9150566957436944203852) (lf 12550824091) (lf 12550824091)) (lf 15101305051) (lf 3375405)) (node (node (lf 120409073885339) (lf 8412670146501176623132) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277897) (lf 1103463281961631756) (lf 13356277897) (lf 13356277897)) (lf 1892455) (lf 3440993)) (node (node (lf 99517413499013) (lf 8412697176895033917484) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027448519) (lf 6051198665889813790732) (lf 14027448519) (lf 14027448519)) (lf 1076488969238724782) (lf 810742494416699403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862082686615563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11141415048) (lf 9150404814656219037748) (lf 11141415048) (lf 11141415048)) (node (lf 1712333) (lf 7453178237092054122508) (lf 1712333) (lf 1712333)) (lf 2023651)) (node (node (lf 918828892453707908) (lf 8412490000317058220056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550840499) (lf 8043744286519220420662) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 7674755344256643710998) (lf 48934106603545) (lf 48934106603545)) (lf 3227907)) (node (node (lf 7822230220957885309074) (lf 9150620972045170425880) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 14161584323) (lf 8486529211176512684116) (lf 14161584323) (lf 14161584323)) (lf 1008928926708973774) (lf 3473723)) (node (node (lf 14832345237) (lf 7527082324569524437036) (lf 14832345237) (lf 14832345237)) (node (lf 120410282221763) (lf 1130514567479771162) (lf 120410282221763) (lf 120410282221763)) (lf 1108016365720617126) (lf 3162479))) (node (node (node (lf 4630814725) (lf 954875280248963148) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 8633995059783214399540) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 972854491231944716) (lf 14295916691) (lf 14295916691)) (lf 2007253)) (node (node (lf 1695919) (lf 7527091320773662916632) (lf 1695919) (lf 1695919)) (node (lf 93091568025196665124454420) (lf 8634112154473037873206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043033) (lf 93465468076074) (lf 136903762043033) (lf 136903762043033)) (lf 3293455)) (node (node (lf 963853893275631750) (lf 7527082315773431414812) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 125907840311491) (lf 8634103164865969160278) (lf 125907840311491) (lf 125907840311491)) (lf 1859683) (lf 3375437)) (node (node (lf 2617548835) (lf 8633895976193365557292) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104460) (lf 1130517867088445482) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 131407411962027) (lf 3506553))) (node (node (node (lf 1237127) (lf 1053962166686400523) (lf 1237127) (lf 1237127)) (node (lf 11068316686594672508964) (lf 8412697181293080428596) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9003002018649834406084) (lf 7231862348601457147924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781975)) (node (node (lf 10134659219) (lf 9150422813661565763608) (lf 10134659219) (lf 10134659219)) (node (lf 8120623129) (lf 8634085135074296856634) (lf 8120623129) (lf 8120623129)) (lf 122610379350219) (lf 3490077)) (node (node (lf 10268876937) (lf 8633895967397272535068) (lf 10268876937) (lf 10268876937)) (node (lf 12027736550504854511622) (lf 9150639026026098540640) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 57731139264581) (lf 3359063)) (node (node (lf 10773132750418740527108) (lf 8043735273822407524396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695823) (lf 7674476113383164837896) (lf 1695823) (lf 1695823)) (lf 15906480301) (lf 126452897726475))) (node (node (node (lf 1155085) (lf 7822122132363240767512) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 8264979114614571089974) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631495) (lf 7305793440084505690132) (lf 122609976631495) (lf 122609976631495)) (lf 958525)) (node (node (lf 99516071190675) (lf 8265105198911463276568) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124077) (lf 8634103159368411021388) (lf 4094124077) (lf 4094124077)) (lf 15101305045) (lf 3178801)) (node (node (lf 119859250954395) (lf 8265105201110486532124) (lf 119859250954395) (lf 119859250954395)) (node (lf 14564335813) (lf 1130488178260787212) (lf 14564335813) (lf 14564335813)) (lf 57731273252903) (lf 3375461)) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 7231790286609372577804) (lf 14966972619) (lf 14966972619)) (lf 15973843152) (lf 954857688062918700)))) (node (node (node (node (lf 1204359) (lf 1008905281637974068) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 8043618184630142189620) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 7969732107153134878732) (lf 15101206673) (lf 15101206673)) (lf 2056403)) (node (node (lf 647185) (lf 6715425574329711493144) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 8634040096878999814198) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 7305676349792728727578) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 1237015) (lf 6862963500321660567580) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 9150621005030519259220) (lf 15235342531) (lf 15235342531)) (lf 122610177982670) (lf 3178821)) (node (node (lf 6375596055) (lf 8264952087519248678956) (lf 6375596055) (lf 6375596055)) (node (lf 981897982156300482) (lf 137999044902938) (lf 981897982156300482) (lf 981897982156300482)) (lf 197920146923622) (lf 3482023))) (node (node (node (lf 13221568645) (lf 1008922873824018516) (lf 13221568645) (lf 13221568645)) (node (lf 1053944578930204834) (lf 8265096207105371308084) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698569923) (lf 882782499758440460) (lf 14698569923) (lf 14698569923)) (lf 8121147495)) (node (node (lf 3288473609) (lf 8264961083723387158552) (lf 3288473609) (lf 3288473609)) (node (lf 134152566636692) (lf 9150503897146556252218) (lf 134152566636692) (lf 134152566636692)) (node (lf 136903762026649) (lf 111057654333488) (lf 136903762026649) (lf 136903762026649)) (lf 3277079)) (node (node (lf 1253401) (lf 8264952078723155656732) (lf 1253401) (lf 1253401)) (node (lf 15369674949) (lf 8412724223781565628506) (lf 15369674949) (lf 15369674949)) (lf 6778806307) (lf 3490125)) (node (node (lf 11476967587) (lf 8264979109117012951084) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301387) (lf 138002265882672) (lf 121510062301387) (lf 121510062301387)) (lf 9224444023324234498218) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 1053965465221333003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068316686594672459788) (lf 8412724202890844700724) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 9003002018649834291348) (lf 7969741118750436147220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2039929)) (node (node (lf 10403111059) (lf 8265060162915189489688) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 8265096220299510841420) (lf 1531963) (lf 1531963)) (lf 122610245066907) (lf 3211559)) (node (node (lf 1269787) (lf 9150422815860589019164) (lf 1269787) (lf 1269787)) (node (lf 14430101703) (lf 1130480481410842632) (lf 14430101703) (lf 14430101703)) (lf 13134604255219359170596) (lf 3359067)) (node (node (lf 99517413499043) (lf 8634031084182186917932) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449747535) (lf 7969669054559328321544) (lf 7449747535) (lf 7449747535)) (lf 13503516619794991923246) (lf 954846689523597323))) (node (node (node (lf 81000833945388945089052676) (lf 8412417942723020161048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 8265060179407863906358) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 7674737328758622568468) (lf 122609976533143) (lf 122609976533143)) (lf 2007277)) (node (node (lf 117110136283283) (lf 9150548914451132366872) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009373) (lf 8043744303011894837332) (lf 4094009373) (lf 4094009373)) (lf 14832803997) (lf 3326257)) (node (node (lf 33537051025421) (lf 9150566931048665137180) (lf 33537051025421) (lf 33537051025421)) (node (lf 118761216065732) (lf 1130488178797658132) (lf 118761216065732) (lf 118761216065732)) (lf 108203214782563297027211302) (lf 3506533)) (node (node (lf 10847144912193109417990) (lf 8634103141776224976940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040845519) (lf 7969660049559096819724) (lf 16040845519) (lf 16040845519)) (lf 974947) (lf 1026915279751708683))))) (node (node (node (node (node (lf 286725) (lf 1116987274648551468) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 7822239241346715402292) (lf 12282355879) (lf 12282355879)) (node (lf 14027448525) (lf 7231799293808627335180) (lf 14027448525) (lf 14027448525)) (lf 13651122103079349665842)) (node (node (lf 95118293049477) (lf 6715389545532692463640) (lf 95118293049477) (lf 95118293049477)) (node (lf 167129056116752) (lf 7896161326730020814902) (lf 167129056116752) (lf 167129056116752)) (node (lf 9076798002144061571222) (lf 936830093333495828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 25636552798)) (node (node (lf 117110136316053) (lf 8412724187497681911832) (lf 117110136316053) (lf 117110136316053)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (lf 6510338139) (lf 3506485)) (node (node (lf 10478020865789331144716) (lf 8486529180390187106332) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118761216049288) (lf 1130493676758532122) (lf 118761216049288) (lf 118761216049288)) (lf 135805726941351) (lf 3309929))) (node (node (node (lf 1597603) (lf 1053941277911760948) (lf 1597603) (lf 1597603)) (node (lf 96218878664867) (lf 9150422829054728552500) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107603027) (lf 7305676342096147333132) (lf 6107603027) (lf 6107603027)) (lf 9224480056518695862450)) (node (node (lf 647215) (lf 8043591147639215128600) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 9150566945342316298294) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 7453250307880231714852) (lf 14564384981) (lf 14564384981)) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 8264916049926136627228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042086981) (lf 8634058128869695373398) (lf 55531042086981) (lf 55531042086981)) (lf 193520556818512) (lf 3260743)) (node (node (lf 15100780689) (lf 7527091331768779194412) (lf 15100780689) (lf 15100780689)) (node (lf 1679437) (lf 1130512369261789222) (lf 1679437) (lf 1679437)) (lf 1630363545429098570) (lf 3506547))) (node (node (node (lf 13221666949) (lf 1053958870097805396) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8043744285419708792884) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933972254741) (lf 8191327223218675843084) (lf 48933972254741) (lf 48933972254741)) (lf 974903)) (node (node (lf 14026940557) (lf 7527109335172172431384) (lf 14026940557) (lf 14026940557)) (node (lf 12282290327) (lf 9150539925943575281722) (lf 12282290327) (lf 12282290327)) (node (lf 1794139) (lf 972888577166475338) (lf 1794139) (lf 1794139)) (lf 3522841)) (node (node (lf 1677893641) (lf 6863008536317934354460) (lf 1677893641) (lf 1677893641)) (node (lf 125907840311429) (lf 9150612001129799385178) (lf 125907840311429) (lf 125907840311429)) (lf 15369789603) (lf 3342673)) (node (node (lf 15235080355) (lf 8043699245025388494892) (lf 15235080355) (lf 15235080355)) (node (lf 130305886871693) (lf 1130517868967493702) (lf 130305886871693) (lf 130305886871693)) (lf 15906726093) (lf 3539325))) (node (node (node (lf 1122437) (lf 1117019159478976523) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 8634103146174271488052) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 7674611227969055965204) (lf 52232641470535) (lf 52232641470535)) (lf 136905708437720)) (node (node (lf 7748434236364146507923) (lf 7896161310237346398232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414163272302936090) (lf 8265105227498765598796) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 9224371956933029609626) (lf 3195179)) (node (node (lf 85232590957989897410068490) (lf 7896161312436369653788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8486466157489704943750) (lf 1130525561388253192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1099004218327990436) (lf 3318163)) (node (node (lf 12148056197) (lf 8634040091381441675308) (lf 12148056197) (lf 12148056197)) (node (lf 7449731143) (lf 972852293282758664) (lf 7449731143) (lf 7449731143)) (lf 16040911023) (lf 810733698323546123)))) (node (node (node (node (lf 548875) (lf 918833289090400308) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 8412535051706494795828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712335) (lf 6125012663782550487052) (lf 1712335) (lf 1712335)) (lf 2007251)) (node (node (lf 918820095555379332) (lf 7895981166252251250712) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3959873587) (lf 8486457137089800208438) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 972859988790083606) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 117110136283269) (lf 8634103130781108699160) (lf 117110136283269) (lf 117110136283269)) (node (lf 5033746499) (lf 8486511196778003169364) (lf 5033746499) (lf 5033746499)) (lf 123710025195727) (lf 3359035)) (node (node (lf 14832345243) (lf 9150638988642703196188) (lf 14832345243) (lf 14832345243)) (node (lf 99740291233317385788735498) (lf 137999044444186) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1108016365720846502) (lf 3457387))) (node (node (node (lf 2483101701) (lf 1026922976333217803) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 8265060178308352278580) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430150867) (lf 8191120057635816423436) (lf 14430150867) (lf 14430150867)) (lf 958517)) (node (node (lf 1695889) (lf 8633886957998994522136) (lf 1695889) (lf 1695889)) (node (lf 4094074901) (lf 9150593966940080570422) (lf 4094074901) (lf 4094074901)) (node (lf 136904298930391) (lf 90166933192740) (lf 136904298930391) (lf 136904298930391)) (lf 3211535)) (node (node (lf 118209782161559) (lf 9150359765465805717532) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295802051) (lf 8634085150467459645526) (lf 14295802051) (lf 14295802051)) (lf 15101321433) (lf 3244363)) (node (node (lf 1843345) (lf 8264961094718503436332) (lf 1843345) (lf 1843345)) (node (lf 44535388872717) (lf 138000118186026) (lf 44535388872717) (lf 44535388872717)) (lf 131407546245323) (lf 3424633))) (node (node (node (lf 319495) (lf 1008926169741606923) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 8634040095779488186420) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308436063486509076) (lf 7969669061156398088212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712130791)) (node (node (lf 1204243) (lf 8412553050711841521688) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 9150548933142830039098) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1558297154224275482) (lf 3391773)) (node (node (lf 10268893333) (lf 8264961085922410414108) (lf 10268893333) (lf 10268893333)) (node (lf 12027664488512300269574) (lf 8634103170363527299168) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772442819) (lf 3473749)) (node (node (lf 1351717) (lf 8633995055385167888428) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 6272523563778688778248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941677) (lf 3441023))) (node (node (node (lf 221195) (lf 6715317487938654404632) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 9150639001836842729524) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 936830091722620948) (lf 122610110881991) (lf 122610110881991)) (lf 2056427)) (node (node (lf 46731190542357) (lf 8486457120597125791768) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550758555) (lf 8486511192379956658252) (lf 12550758555) (lf 12550758555)) (lf 14832853205) (lf 3457325)) (node (node (lf 120409073868947) (lf 8486457122796149047324) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564335815) (lf 1130484879725854732) (lf 14564335815) (lf 14564335815)) (lf 57731273482311) (lf 3490145)) (node (node (lf 125906229502117) (lf 8486484153190006341676) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966989007) (lf 6124985642184786214924) (lf 14966989007) (lf 14966989007)) (lf 16040960209) (lf 837764092583575563)))) (node (node (node (node (lf 1204357) (lf 963869282075574283) (lf 1204357) (lf 1204357)) (node (lf 11141415048) (lf 7527109350565335220276) (lf 11141415048) (lf 11141415048)) (node (lf 15101206733) (lf 8781343810401557757964) (lf 15101206733) (lf 15101206733)) (lf 2023635)) (node (node (lf 139275) (lf 8486276976612030644248) (lf 139275) (lf 139275)) (node (lf 12148170915) (lf 8265105215404137693238) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 8191264178321450680342) (lf 66526963769431) (lf 66526963769431)) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 9150638986443679940632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 15235326147) (lf 8634103163766457532500) (lf 15235326147) (lf 15235326147)) (lf 123160269373654) (lf 3522875)) (node (node (lf 990878240020267148) (lf 7822230229749414133804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314784459) (lf 1130517866014703642) (lf 129207314784459) (lf 129207314784459)) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1026932871938015243) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654370) (lf 9150503893848021368884) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698602707) (lf 76972793659404) (lf 14698602707) (lf 14698602707)) (lf 2007221)) (node (node (lf 113261375783046) (lf 7822239225953552613400) (lf 113261375783046) (lf 113261375783046)) (node (lf 99517816152213) (lf 9150620988537844842550) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 8191327239711350259754) (lf 15101272277) (lf 15101272277)) (lf 3326223)) (node (node (lf 7896026202252887867526) (lf 7822230220953321111580) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125908377182403) (lf 9150611998930776129622) (lf 125908377182403) (lf 125908377182403)) (lf 6913040483) (lf 3391821)) (node (node (lf 2885984291) (lf 9150404810258172526636) (lf 2885984291) (lf 2885984291)) (node (lf 1495237412451287052) (lf 1130525563669954602) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407411765419) (lf 3187075))) (node (node (node (lf 1368199) (lf 1117012563415990362) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 8486484157588052852788) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406036) (lf 7453223277486374420500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943)) (node (node (lf 10403094675) (lf 7822338305145354944536) (lf 10403094675) (lf 10403094675)) (node (lf 8120606745) (lf 9150593969139103825978) (lf 8120606745) (lf 8120606745)) (lf 121510733439179) (lf 3522845)) (node (node (lf 14563877013) (lf 9150404801462079504412) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 55531981545509) (lf 3408215)) (node (node (lf 11611185315) (lf 8265096202707324796972) (lf 11611185315) (lf 11611185315)) (node (lf 5436465227) (lf 5534689829625983565832) (lf 5436465227) (lf 5436465227)) (lf 1957999) (lf 774702701744422923))) (node (node (node (lf 42333143932933) (lf 7895909108658213191704) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433771) (lf 9150422830154240180278) (lf 1433771) (lf 1433771)) (node (lf 122609976631447) (lf 7453367392674450538516) (lf 122609976631447) (lf 122609976631447)) (lf 25502318652)) (node (node (lf 117108257235091) (lf 8412679151501408124952) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124061) (lf 9150611993433217990732) (lf 4094124061) (lf 4094124061)) (lf 15101305037) (lf 3211569)) (node (node (lf 119859250946194) (lf 8412679153700431380508) (lf 119859250946194) (lf 119859250946194)) (node (lf 14027366537) (lf 1130496974353940492) (lf 14027366537) (lf 14027366537)) (lf 56631493189671) (lf 3391845)) (node (node (lf 10846928735012479320070) (lf 8634085127377715462188) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 7305577262904345001996) (lf 16040714443) (lf 16040714443)) (lf 1949904) (lf 954857684640038923)))) (node (node (node (node (lf 1335431) (lf 1008905279020367883) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 8264979113515059462196) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712273) (lf 738667311682322444) (lf 1712273) (lf 1712273)) (lf 2056371)) (node (node (lf 385035) (lf 6862999526919656341528) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 9150548930943806783542) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 7453250302382673575962) (lf 53332287332377) (lf 53332287332377)) (lf 3178761)) (node (node (lf 30238650343447) (lf 7527046286976412385308) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 9150639019429028773972) (lf 14161633475) (lf 14161633475)) (lf 1843297) (lf 3195205)) (node (node (lf 10537345169) (lf 8412526040109193527340) (lf 10537345169) (lf 10537345169)) (node (lf 1053955576194228418) (lf 1130534358689366042) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 197920146923620) (lf 3359091))) (node (node (node (lf 10000375941) (lf 1008922871206674443) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 8412670159695316156468) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 7453376395475658784780) (lf 14698569875) (lf 14698569875)) (lf 8121147479)) (node (node (lf 5435957257) (lf 8412535036313332006936) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 7896161328929044070458) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 999917870841004080) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 1677910037) (lf 8412526031313100505116) (lf 1677910037) (lf 1677910037)) (node (lf 14295801989) (lf 8486511200076538052698) (lf 14295801989) (lf 14295801989)) (lf 7181492323) (lf 3539277)) (node (node (lf 12013838499) (lf 8412553061706957799468) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 138002668585008) (lf 114912724082829) (lf 114912724082829)) (lf 9224444023324234301610) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 1117015860944044043) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119165653132) (lf 8486511179185817124916) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 8191102047635353419796) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 12013723795) (lf 8412634115505134338072) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 8486457149184428113996) (lf 33539064422427) (lf 33539064422427)) (lf 122610245001371) (lf 3227943)) (node (node (lf 50031738724379) (lf 8412634117704157593628) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503843527) (lf 1130488177992351752) (lf 15503843527) (lf 15503843527)) (lf 13134604253569890156580) (lf 3391835)) (node (node (lf 125905692565667) (lf 9150539918246993887276) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 6272586614173472079880) (lf 5302214727) (lf 5302214727)) (lf 16040943847) (lf 1008889885857349643))) (node (node (node (lf 112709673787525) (lf 8486204919017992585240) (lf 112709673787525) (lf 112709673787525)) (node (lf 1958063) (lf 8412634131997808754742) (lf 1958063) (lf 1958063)) (node (lf 135804653068439) (lf 7969885233938512265236) (lf 135804653068439) (lf 135804653068439)) (lf 1941725)) (node (node (lf 99516339658901) (lf 8265123213309972791320) (lf 99516339658901) (lf 99516339658901)) (node (lf 1532087) (lf 8265105231896812109908) (lf 1532087) (lf 1532087)) (lf 14832738461) (lf 3309875)) (node (node (lf 33537050976269) (lf 8412724189696705167388) (lf 33537050976269) (lf 33537050976269)) (node (lf 972891882010476680) (lf 1130488178931875862) (lf 972891882010476680) (lf 972891882010476680)) (lf 131407143526599) (lf 3539301)) (node (node (lf 88859811120685952352403462) (lf 9150611975841031946284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 8191020978444014092300) (lf 1712209) (lf 1712209)) (lf 974931) (lf 1035922479140667399))))) (node (node (node (node (node (lf 548869) (lf 1116987273641295883) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 7896026217641687826484) (lf 15503581351) (lf 15503581351)) (node (lf 123709085573325) (lf 7453160222693544607756) (lf 123709085573325) (lf 123709085573325)) (lf 2023669)) (node (node (lf 112710479093893) (lf 6862963498122637312024) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 972858890352525332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25636487262)) (node (node (lf 99516339626117) (lf 8486511163792654336024) (lf 99516339626117) (lf 99516339626117)) (node (lf 4765294659) (lf 8265123246295321624660) (lf 4765294659) (lf 4765294659)) (lf 6510338135) (lf 3522869)) (node (node (lf 1279055281468375052) (lf 8634103132980131954716) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1663051) (lf 1130494776270176282) (lf 1663051) (lf 1663051)) (lf 131407143297191) (lf 3359083))) (node (node (node (lf 873787397950718084) (lf 1053941275965161483) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102816082665643) (lf 7822338320538517733428) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 7453250294686092181516) (lf 5704933443) (lf 5704933443)) (lf 991349)) (node (node (lf 81605370723245044590002182) (lf 8264952076524132401176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187621) (lf 8412724203990356328502) (lf 3557187621) (lf 3557187621)) (node (lf 136903762043093) (lf 7969759141945038684196) (lf 136903762043093) (lf 136903762043093)) (lf 3195149)) (node (node (lf 84023517546408279848181766) (lf 8412490002516081475612) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 55531042021381) (lf 9150566962934502342742) (lf 55531042021381) (lf 55531042021381)) (lf 1585320401457315920) (lf 3293511)) (node (node (lf 1843357) (lf 7822239236948668891180) (lf 1843357) (lf 1843357)) (node (lf 44535388921925) (lf 1130514568285077542) (lf 44535388921925) (lf 44535388921925)) (lf 1630363545429098538) (lf 3252619))) (node (node (node (lf 13221798021) (lf 1053958868151468043) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898341) (lf 8265105214304626065460) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308436063486623812) (lf 972854492306014220) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 7986798679)) (node (node (lf 1187977) (lf 7822257240352062128152) (lf 1187977) (lf 1187977)) (node (lf 16577388711) (lf 8265105217603160948794) (lf 16577388711) (lf 16577388711)) (node (lf 52232909840411) (lf 8781650096957661364312) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 5972893717) (lf 7527091322972686172188) (lf 5972893717) (lf 5972893717)) (node (lf 125908377182341) (lf 9150621008329054142554) (lf 125908377182341) (lf 125908377182341)) (lf 15772475619) (lf 3375445)) (node (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 1130517869235929162) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726061) (lf 3359103))) (node (node (node (lf 1187977) (lf 1117021358502264843) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 9150611980239078457396) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 7969759133148945661972) (lf 52232641372183) (lf 52232641372183)) (lf 16712122612)) (node (node (lf 1220629) (lf 8043735262827291246616) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 8486466156383682871372) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 9224362949183415074970) (lf 3244331)) (node (node (lf 102814874558611) (lf 8043735265026314502172) (lf 102814874558611) (lf 102814874558611)) (node (lf 14027382981) (lf 137997836943368) (lf 14027382981) (lf 14027382981)) (lf 9003074083391570215076) (lf 3375457)) (node (node (lf 15369412773) (lf 9150548925446248644652) (lf 15369412773) (lf 15369412773)) (node (lf 7449862223) (lf 5534689831825006821388) (lf 7449862223) (lf 7449862223)) (lf 131407411994831) (lf 954848891969896476)))) (node (node (node (node (lf 286739) (lf 918833285130780683) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 8486322028001467220020) (lf 11208532105) (lf 11208532105)) (node (lf 15101206735) (lf 6272586616372495335436) (lf 15101206735) (lf 15101206735)) (lf 2007219)) (node (node (lf 918828891648401540) (lf 8043555118842196099096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92484965266054652776169490) (lf 8634031089679745056822) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332287348821) (lf 7453367393773962166294) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 9150611964845915668504) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13356277955) (lf 8634085149367948017748) (lf 13356277955) (lf 13356277955)) (lf 123710025162959) (lf 3391803)) (node (node (lf 86322065875085) (lf 6715425585324827770924) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 1130511268944838682) (lf 120410416455883) (lf 120410416455883)) (lf 1071983720075411622) (lf 3506539))) (node (node (node (lf 4630585349) (lf 1035930175722176523) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649251) (lf 8412634130898297126964) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698586323) (lf 765688909446594572) (lf 14698586323) (lf 14698586323)) (lf 2040053)) (node (node (lf 1433735) (lf 9150395792063801491480) (lf 1433735) (lf 1433735)) (node (lf 3557072917) (lf 8634103147273783115830) (lf 3557072917) (lf 3557072917)) (node (lf 16711885015) (lf 972868785957175334) (lf 16711885015) (lf 16711885015)) (lf 3244303)) (node (node (lf 118209782145171) (lf 6715425576528734748700) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543875) (lf 9150593984532266614870) (lf 15369543875) (lf 15369543875)) (lf 15101321425) (lf 3293515)) (node (node (lf 123155772539024) (lf 8412535047308448284716) (lf 123155772539024) (lf 123155772539024)) (node (lf 1495239061920104516) (lf 1130512369530224682) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407546245291) (lf 3449251))) (node (node (node (lf 581639) (lf 1026940568519524363) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9150548929844295155764) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237781) (lf 675621314945531924) (lf 121510599237781) (lf 121510599237781)) (lf 16712130775)) (node (node (lf 1812127763) (lf 8486340027006813945880) (lf 1812127763) (lf 1812127763)) (node (lf 3691421721) (lf 8412724206189379584058) (lf 3691421721) (lf 3691421721)) (lf 1558297154224209946) (lf 3440925)) (node (node (lf 10268893321) (lf 8412535038512355262492) (lf 10268893321) (lf 10268893321)) (node (lf 12027736546106338197510) (lf 9150612004428334268512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15772442787) (lf 3490133)) (node (node (lf 55528894275619) (lf 9150503889449974857772) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854107422429315212) (lf 7231754255613330292744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941) (lf 3473791))) (node (node (node (lf 352267) (lf 6862891440528599253016) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 7527109351664846848054) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 972858889278455828) (lf 122610110881943) (lf 122610110881943)) (lf 2056411)) (node (node (lf 46732801155093) (lf 9150539907251877609496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126002723126591642) (lf 9150593979034708475980) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 14832853197) (lf 3506477)) (node (node (lf 102265051635858) (lf 8634031075386093895708) (lf 102265051635858) (lf 102265051635858)) (node (lf 14027382921) (lf 675616917771436044) (lf 14027382921) (lf 14027382921)) (lf 61029942616135) (lf 3514795)) (node (node (lf 125905692565637) (lf 8634058105779951190060) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 6272559594774731063308) (lf 16040730831) (lf 16040730831)) (lf 15973843152) (lf 918828891043889196)))) (node (node (node (node (lf 1335429) (lf 981883683873701940) (lf 1335429) (lf 1335429)) (node (lf 1360008) (lf 7822257255745224917044) (lf 1360008) (lf 1360008)) (node (lf 14027432081) (lf 6272631652368769122316) (lf 14027432081) (lf 14027432081)) (lf 2023603)) (node (node (lf 253969) (lf 8633850929201975492632) (lf 253969) (lf 253969)) (node (lf 12148170899) (lf 8412679167994082541622) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 8191327228716233981974) (lf 53332287348761) (lf 53332287348761)) (lf 3293443)) (node (node (lf 7822230220957683957892) (lf 6641602571436743295004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13624729795) (lf 9150611997831264501844) (lf 13624729795) (lf 13624729795)) (lf 123160269373646) (lf 3350935)) (node (node (lf 2080595991) (lf 7896017206044386557996) (lf 2080595991) (lf 2080595991)) (node (lf 120410416439491) (lf 1130522264061280282) (lf 120410416439491) (lf 120410416439491)) (lf 66527500755045) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1035940071326973963) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438178) (lf 7896161325630509187124) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430134467) (lf 7453367388276404027404) (lf 14430134467) (lf 14430134467)) (lf 2023543)) (node (node (lf 1187857) (lf 7896026202248525037592) (lf 1187857) (lf 1187857)) (node (lf 134152566751396) (lf 9150639002936354357302) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885013) (lf 972870984980430890) (lf 16711885013) (lf 16711885013)) (lf 3162391)) (node (node (lf 963870386017198214) (lf 7896017197248293535772) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 14295867589) (lf 9150621006130030886998) (lf 14295867589) (lf 14295867589)) (lf 7181475939) (lf 3440973)) (node (node (lf 2886000675) (lf 7527109346167288709164) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920055308) (lf 138000118644778) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 1630343) (lf 1026943867054456843) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508940) (lf 8634058110177997701172) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 9002984002601856041108) (lf 7674584206371291693076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577650871)) (node (node (lf 12013707411) (lf 7896125281440327368728) (lf 12013707411) (lf 12013707411)) (node (lf 171527438237720) (lf 9150611983537613340730) (lf 171527438237720) (lf 171527438237720)) (lf 121510733373595) (lf 3227941)) (node (node (lf 14563877001) (lf 8264979100320919928860) (lf 14563877001) (lf 14563877001)) (node (lf 14430036163) (lf 9150639028225121796196) (lf 14430036163) (lf 14430036163)) (lf 57731139018789) (lf 3424599)) (node (node (lf 12148056227) (lf 8412670155297269645356) (lf 12148056227) (lf 12148056227)) (node (lf 5436465223) (lf 7305577260705321746440) (lf 5436465223) (lf 5436465223)) (lf 7449960551) (lf 810731504870522904))) (node (node (node (lf 42334217805837) (lf 8043483061248158040088) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 7822338321638029361206) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 7674728321559367811092) (lf 118211661586583) (lf 118211661586583)) (lf 2056429)) (node (node (lf 99516339626131) (lf 8486466127796380549144) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 9150621000632472748108) (lf 4094074925) (lf 4094074925)) (lf 15101304989) (lf 3244337)) (node (node (lf 1286173) (lf 8486466129995403804700) (lf 1286173) (lf 1286173)) (node (lf 14564237449) (lf 1130517865075179532) (lf 14564237449) (lf 14564237449)) (lf 61029808136231) (lf 3424613)) (node (node (lf 10847144907794593103878) (lf 9150593961442522431532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 7453151215494289850380) (lf 14966972615) (lf 14966972615)) (lf 1933520) (lf 981879282806915083)))) (node (node (node (node (lf 1597575) (lf 1026919680147488820) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 8412553066105004310580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206673) (lf 7453232280287582666764) (lf 15101206673) (lf 15101206673)) (lf 1859795)) (node (node (lf 647179) (lf 7527082313574408159256) (lf 647179) (lf 647179)) (node (lf 12550824099) (lf 8265123229802647207990) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 84669375053850) (lf 66526426865689) (lf 66526426865689)) (lf 3227913)) (node (node (lf 47832447000599) (lf 7822194192156302082076) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 8265123247394833252438) (lf 15235375299) (lf 15235375299)) (lf 53332690018385) (lf 3162439)) (node (node (lf 1286297) (lf 8486313016404165951532) (lf 1286297) (lf 1286297)) (node (lf 1053962173398221003) (lf 1130496976098770982) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1925227) (lf 3391859))) (node (node (node (lf 11074117765) (lf 1026937272333533268) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8486457135990288580660) (lf 1417261) (lf 1417261)) (node (lf 8043744303020015894674) (lf 7969903243938975268876) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147447)) (node (node (lf 5436219409) (lf 8486322012608304431128) (lf 5436219409) (lf 5436219409)) (node (lf 3691405335) (lf 8265096210403906191418) (lf 3691405335) (lf 3691405335)) (node (lf 15101272217) (lf 118754235842608) (lf 15101272217) (lf 15101272217)) (lf 3326231)) (node (node (lf 1677910025) (lf 8486313007608072929308) (lf 1677910025) (lf 1677910025)) (node (lf 15369543813) (lf 8634085152666482901082) (lf 15369543813) (lf 15369543813)) (lf 15504023779) (lf 3178833)) (node (node (lf 15235063971) (lf 9150422824656682041388) (lf 15235063971) (lf 15235063971)) (node (lf 121509793849541) (lf 138003608223792) (lf 121509793849541) (lf 121509793849541)) (lf 9224435015574619766954) (lf 3441021))) (node (node (node (lf 1188959098322862084) (lf 1035953265466703883) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129753983303844) (lf 8634085131775761973300) (lf 129753983303844) (lf 129753983303844)) (node (lf 52232775721031) (lf 747678908983590932) (lf 52232775721031) (lf 52232775721031)) (lf 8121147481)) (node (node (lf 14161207443) (lf 8486421091800106762264) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 8634031101774372962380) (lf 32439015923739) (lf 32439015923739)) (lf 120410684874907) (lf 3260711)) (node (node (lf 50031738740763) (lf 8486421093999130017820) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503909063) (lf 1130496974085505032) (lf 15503909063) (lf 15503909063)) (lf 13134604255219358924836) (lf 3440987)) (node (node (lf 12148121765) (lf 8043744281021662281772) (lf 12148121765) (lf 12148121765)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (lf 16040943823) (lf 1035911484024225803))) (node (node (node (lf 95118293082253) (lf 8633778871607937433624) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 8486421108292781178934) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804116066455) (lf 7674755343157132083220) (lf 135804116066455) (lf 135804116066455)) (lf 137455329968348)) (node (node (lf 117108525703317) (lf 8412697165899917639704) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532079) (lf 8412679184486756958292) (lf 1532079) (lf 1532079)) (lf 8265136760400524181660) (lf 3375413)) (node (node (lf 1279038238836817932) (lf 8486511165991677591580) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 114362498449544) (lf 1130496975025029142) (lf 114362498449544) (lf 114362498449544)) (lf 131407143526567) (lf 3457383)) (node (node (lf 11745419427) (lf 9150620983040286703660) (lf 11745419427) (lf 11745419427)) (node (lf 1513254010252525584) (lf 666609717644263436) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 811091) (lf 1035922479140667403))))))
set_option maxRecDepth 524288 in
private def p30256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35d45e2470d811e19e433b8b77016a2dec1fa83ef028a051c1e38b5d06ee2e5a304c6090e1a1f243dc82f316b136a632185070d092d665ac86749adf19c4679cbc90605182617982e305ca0a2c11f8cf3178e2d743048b73048a2e32304c0c11b5201445e486090cde187433680b516ee069c6c682b914be0fec52b8505173133ce5e3823f171a09141208b73170a00fc304861d0cda030c5bb808b16f60ae40cf814511592f2613e8d8c978f35d430e8611178b19c46c6827d060636e41664bb7851a0b8a5bbc0c31add2d8e5c585a317251cbe33b8cf30bed0e2e3388d8d04fa0c0c6bc8de71b1a09f46b6861d0c2219dc15e82cd0716085c1b785f6871735d46d38de11b9a2edc05b809b017202fc6f68def07ea0fbc1fd8b6317522ddc5ca8bc9178e2f146bb8035011e0c3426386e1074a1d94397838a9bdf1864308866d0b2217aa6f6cbb31bd70fbc05a4de184ce09a45cf4bb79b9a35d46d386190c2209fc37b87a70dba2edc6bb8b870b2219b42f58de107f637aa5dbcdcd173e2ebc0fd8573176d37ae0cc8baa9bd30fec28b4de79b1a09f433883031b7308246ae4da380962ed45d78db90336368a5d2c3e307be2e926f2c0c11b51378e06a8d609bc319b42f583d31ae5368613a86710cda08e411f8da09bbf1e9c36e4ba78f4e1a7a5d2cba71a322e926eec04b014e36c40944ddb84d60a0a6dac7c90e191b960db822184421b946da82809b7719c430e8611059a0c0a671c2bd1aed2dd6302867519c61e723e3c6950d091b1e3138d510d2b19d467187c68d230664346c0a70d561a34379828282c701c4348804d1b762ed40cc8d731b762ed4263819900e201340b180a70d2302fc05d8bb306de2d7a0b1c23f00e2013435686af0d221a54363872b0dba07ec0fb82bd001e00446b58163071605dc1d2807701222dd26ecc7b70dc936be6d786dc9baf01346e44dbb87ee36ea6eac041011d36a601a808a8d371ca4053869b0d691a6636c86e10d1a1a6434e87271b51374e35780a68e47029c35586af0d1a1a5434e87231b5336a402f4dd18f4e1c8a6e7c6e10eca1c9a6e6c04d009e2e926e5c66f19e537260db81f69b8f19842cd4dc5861a0d3a6e1c13f02413706186846706a936ee3378dba9b7f008411e4dbd84ea08f26ddc47b0a3536e606680cf1ac22e2a6dbc04b017604fc05386ab0d5e1a3434a869d0d721a9e02d8003024101e603c827f0d4e36d63db86f49b670fa405a4dad9b5a029a6d8c6b91b5f1e9c3574dad8d621aec0904dab8d321be25c1cb831732066c5be4b83832e06645c14da9800e0d3a6d3c06d00de2e2a5b1c0bf01762d8a6d2c5d7133d35be0c88d6e8d6f1ed435b4d7180b6029c6b8869c9b47119c09446c98f2a1b226d0c269009a35ca6c1cd830db1367e0cb8120805700ac0a2805a9b3b0af46cdc27f1a2607d26ccc7b50db1365e3db86c69b2719dc338866d04c2098c13a8d929b2b098c6c9c1bb04791cfe346873f07fd36463da871e9b1f029c36387b70d59363633b85f09b1719c433781729adb1874308805300aa0b346b64d8981a604c26c3c12100b6361635b8d838f6a1a726c0c6990dc135fe13c82cc9afb1f2c3c4c7bd0f1135ee37080a70d321aca6bac6710cde35d26bcc6710cda09d411c4d77836e07d26bac0db02e935ce13f80a70de635c63da86aa9adf00f40454d6d8ce202bc1814d6b8ce235a605583029acf18e43418cd599aa198a6b1c6790c3618246b14d6583ce0ada6b1c33b08a53586338866f02e9357e3e586829abb19dc33683010be217dc1f785ea8cd318cc19b84f908a5129e31984a70cd1070e0e181c50c49356e03482169ab3019c1bf4d578a02148a6aac12d0599354e0ae81809aa318e43424d4d8c6a35326a7c41d016934fe3158d3e9a9b0a4415c4d4b837e009a6a4c5230c56108c3b5874b0891351e32286849a8b14846a1c7490f7a1da2682c633085a12a427d80ff08a91bfe3e387c90dfd1c0633a8d050e0135061fe85ee9a7f108c2244d3d884634b269dc64f095e19923d0c7a10c0934e620b85f28d9f1b3c3a5c7af0e9534de317864d0ccd34d63a3875b8f921d6a332c62f0cc934ce3a387538f921d4a698c7af0e0134be0e48277046d34b63258497023e11a2695c6190c1633aa38dc27504691a2e139823686530ca4009871b0f6a1a2a694c5c509de0e541e34d278a421eb43d7876a9a4b18c42b0867d08a5348e0de81bb05dd348617781bb1a3f09d411b4d1d88f611cc0724d1b89e606ba244c317091134661f8831707450ade31a82b69a2f0534069810e9a2b0a04689c6d90f6a1bca177c67105dd344605681ae9a1f1c9435dc7950d75343614982b69a1702c40134d098c52157c683c6750eee34163d787be837f06f40df86249a070fcc1d14d0187f602d267fc5050a4933f6063814f035d33ee27a83d08cd712f43354cf98c5e19aa244c3f10735120e2448615090533de31a81e70ad133d61b3848299e714bc678c3ed0a2d33be2e98ced8c361834675c4fd0cfd33a61c48ce78996339633a875b19c71f243dc45af8b5e09dc11c4ce1838208d266fc7ab0eeb1ef43ba4cdd8cea1bb43cd87c099b70e242684cd98b0e333266bc40b083602d266ac7a919a71f243e34cd181c605c2667c4310866009a666c1c104e60832665c5030856132a331c6270cc5) (ReplayFast.packedGroup 6 0x12c6cf44a78c9e129a2b1c6310ac52e3602a8cd88b7719b42dd420d80aa083222ac63308a9138e33784e28b7f19b42df44e58cde1392273c66f09cd138633784e08263014c098413780a604da09cc053027104d602981348267014c09945618c6215822b4c6310ad1159631885648acf18c42b3445b8c66116a22bc63308ad114e319845288b318cc22c45bd8cda16f22dcc66d0b710ae631a82b8857718d415d46678c5e199a274c66f09d12e2e3268664970f18d46864b6580aa3332015c02b16c92d860158b6096bf00ac5af4b5b80562d6a5b3c02b16cd2e0e13e8dea9703014c0a68d8896ff15340134b7d84b21c0c376c79b0dd92de6029814f02610d9602b836496c702ec5e246a785821a9a3acc50713bd1cc638b87308e5f104c1e346dd80460d2236cc02506911af61af84868d7319145ba46b184ee17aa264c4c916e9029e35880a68d5f0fac05a46ab87da02d2031c3f9016900ae5e380630ce209e418182c5005619bc3978b8280c719bc336867100c61ae43558063973200ac04b80a100c601243368671170e2e343578d7904ea08f411f830303623672357c0630056025c050867116c62dfc5c5402b80561abc5c78d8c8d5f00ac337866d0ce21abc35cc17500460e8c0598b948d5f00ac355c063170e2e3413486d91b1900ae35e86dd16f200ac5e380631716099c5c6402b8dba19c413c8055009219bc5be8d8b02ea03340d180b507a600ac053806f00e22e02015c67104f20c0c15e80490d561abc3da87a70d3a1ae46e1867104f20c0c1628063009200ac3ac4b7d8dba19c413c8303058a0af45bc806317262d8c6d38b7d171a36dc1e983dd1c0e2e4236ec6bd0c3a184433886dd04ca0c0c5cd8d7505992e6e0318b8704d22e3236ec6dd17332f245cacd751b751b760318b8d17262e1c36e83df07aa2e646e58b948dbb018c5c98071009219c40538da10d5e2d8c5c587a704fa1b746718302971f01541fa827b1bea37c236cc66d0cde3464031804907ea378c7068023062235845c78b8d17222e1c5c5802f0176017c34e87b50db22e6c6e44b6380c62d8a5cdc57317352e5e6c8869c9703018c337866d0ce22e4c5d88dbf02e9018e03186bd816e02ec05e8bbd1b1a1a4613e83ef1ad9058e6cb872080c7363403183d31c1619b4338827d060617ac15e81631be237dc10480a51b961a4438f86bd17551a465dd83df177d058e13e83d30d222e040b18df717620f7c6e58bb497030f4c6ff4691977a2eb413b8de680c7018c6c64163976609d45c040638cda19c413e83031be20fbc2f5820900c6058c1338b971be201b40248dcb0d222eaa5cbc06302c6099c3388b7f84fa0c0c15e871f809237e20b1c67104fa0c0c15e80631c1601245c083ef1bee1c7c0b18b97058a383c5bf8bae82c7018c705827d17020fbc38f866d0bd615ac6fb8bb10ce20c0c15e806d02b6012430c8611173e372c2c88de1170a058c5c14b818ce20c0c15e80490cda2ecc5bc8d79047a2ea411f81b104d2366a031c0631b191c7e13a8de680c7382c5de806d009219b433883ef04fa379c18185eb175a0af42b5806317722e846e5826d177e06645c2406384fa37dc5dd83ef0cda17ac2b5804906960c346f9834f17021c7c3da813f00c52dfe1a58bb517622dfc1868da308ce1afc394834c9b730c346dc40638d3a018a5c2cb85014d35de1368d768e571edc3954e158092029c35587b50d3a017c0028d129c2701040464db1814e36c40914e11858a0c0a707cb790cde145c28d86110ce2186c5d9852b06060b142434e0d8cde19b41d14d6d9ada02d2705c6771c130ff42fb4e0784f62e5a20ac4150bed3816024800700bd380e01f80929c0314742004dff8cee09dc6f385f69bfb16845ba4df787ea37da6fdc0bb07ba1c8a6e2c3d5009237126fccba51aed1cfe053873f0d5537de337866d0746007c6fa4de78cda19c411e801d1bcd37d6337866d1bde0e7a6f3c6770cda19c411c823d016a06ec6f346f98eca1be41414df387de1864308866d0ce209f418185eb058a16426f8c6770bed37be20b80b49bdb030c05a4de7818a098a6f1c6710cda09dc11e80250cde0fd41d14dcd84ee08f25dccb9717711ad635a80a6973b01040454b638c122d8c5ce4db98b460e325cbc66d172d1c8e02487228d37119c1f1869b06a536be35580a68d3f1a7c3d386f70505361e02480629af7029c35587b50d3a017a232c46516e9344e6bd81f6978b04fc3534ba59a260a0a3cfc7bd0f3e181202dc049005a016a02ec04900b92e5e2c385ea8dc30124017805c8d7b19bc3368ba48d4f012435387650dc207d400780051b0d1a9e02486a30d7a1a9a5c2cdaf03f51ca638b87288d5b1ab40534b7b8856140c266421f80de087a5bcc66d0ce21ba25b9c7cb0e1f1ef438746e9838209cc11e46978dd2004c3b2869696bb19d43d587bd0f752d662ea859490631f2c3aec7bd0eb91eb63d787ac8d671acc053475996fa378c5bc47498eb21dbc3e8470d8f7a1d22372c0c50bed18263048bc7171a379c5c38269009a0e2c6c98d8d179219b43388d6d01860c0c05a82bd07ea0fbc5c98b9500e202fc372827f17161bdc11e87a703621b740fa46098c1208fc6bc8bc717162e341208245170a2dcc01f8d8d179219b433880c3011620c40cf870d11a1182630e86110c12)) (q (ReplayFast.packedGroup 6 0x16ac41b886309de0e5469485c5172e36bc1e780c501aa063c05a82ff02dd3916277839509c1390e27884509c5f0ec471788429c7b150c2b04e338eca1cca67fce3910a2108421a844910921c342838cfe87630c641d8842f085a388c42888490eba141424a8cff8ed21482368c657025a12a4242445182d6138a1d8c31901ce01b4035845100e201ac36886d50e721dc42948cff091a2144276866908a620dc19183b08633039c313806d00d638cc4218319092a128442487df1a0a04143f4882302fe0be43a04c3986763492228c17f089f390c3f443199c66210c035806f063238f44288e450a02141c424844f09da10bc27184e108a230e461582ed16fd30e6022818f0786030c046444f80da01c4035844f094a30e2722ce331086039c036806b1c861fa40bf86d50ee2148a721c10b01fe208c16a87de9c7b01b40388cd18a0a133c660c75d19431da42914c39998230e46508453031e137c668444f80da113c27684fb194230fe06a8170863338cc42183fd00e201ac1918e3d070a0dec01b831908a619a427684fb091230fc060808c86331474038842f063210b4428851506ca14141f88cc29c7b38cc42184a51092141c29183231c66210c03680710ed21d7471e8e2308a613b4720c8511c7f14142674e2380da01c4210842f1c4538f63b486cd1c66210c073806d00d612e43ef82d51046042c0bf87e89c670ff4073807100de126c71c88511c5e38cc3b44e3b80d20e1271cc06d00e2379c2128e378ebe38d63a584489c671c343c48449089a17fc1918e33106e34a47184e33864601c403783250b56217c2e48d0d10c538c62d588629c5f126c29185010a0a141c4288849086a38bc073862700da01ac3a081850fd213c4271816b16fd1d0636a86748e3b1c743a04e2f9c5e1fa417a82fb05f220bc3ff882303be2e1a717c50510a2141c42484350a0213c4271816b105e0bcc17887ff104603f43ef82d31056077c68d4e2d86461562715c10908b138a62a28543004d389e3b287a49c4b10bc2704e2389a22142710c0ff08a9387e07881849c3b1bc412c4e1b896a14c270cc06d00e213ac2798e1790a2379c4214e0f845a16ea706c07100d613bc41b8e0b9c120eca703c7a5051636d41734b5d96ba198a6ffc28b05cd37ee431885f1bf301c40378df29bef1eb43c54df580e201bc2e485c110be218c6f9c5370b55379e21284d09bc709d417683029bc301343938dd11b02374c00581f69b4301c41f0876e972f13bc27344db869e2e5c02f41a587ee11cc6d084db034a144a6e7c0cb0d55372e02584670f32343c0944dc9805e370e05d805e9b83151c2dc4dbf988615dc61e4dbb806a02326dcc0db16f136be288843509c1369e06d816e9b47174c1e74da189b633426cfc56f0bb5367621a84eb0a1613825bfc0d5031205ba0b9c16f02e6038c27046d784821b5a2c1c54f16fd15f62be85830c49366e27d867e86370c6c18c86249b171ca41a64d899b0607da6bbc35f11d935d63c98d6d8ebe132a6b0c6130ccd346e14882b69a2b1c041594d138d4a1d142004d0d8a821582680c0530169338e27c867e99b312942168668999b177c05a4bc78d3a361a5c1c05317052f165d882e0977f00441a74bbd84d215c42ed4bbb84fa34025dcc5c10b7d2ed61f685188dbf1b7c5c84b8f85822e3a5d9c57318812ec66da87a4975f09a42b88d1503ed2eb6233812897570c3c1b24ba984fa0c0a5d0c1bf03e12e7e6c086a31b0d1ede2b987b71bad2e6e1f58364973302cc18146df8dbe1c2c16b4b95883217da5c9c27d00c52e1620985f68f93377c3a147c59a0e15723e1c02101ba0ae40f842218672173c695856080f30914133806f00f2001411047c18b8e098236bc06f036a088218ac315062618920e9c1d30dae1b9a3dfc7bb0f7b1db429047b98276361a3dbcdcf069d0b6633082d88f6b2e9c02f422184ce088203cc06b00f11ebe0268d128f4f01345c247a180e237ea38fc2690e3d1a6602786988f3701c46dc479987be37023cbc4fb1a3519ae317866a80bf012402f4061809201822aec6290ab90586036816083eb01340fa416580da05921a8c04f06a10d3e027834e869b013c1a64355809e0d521a9c04f06a507e602681f883fb01340fe41f7809a07da0fdc04d03f504a602581288247012c091412580960492093c04b024d0486025812080f701ac03d42b38c5a0aca226c62b0899112e315844a889318ac224422380de088a1c6c0710719111e31584468abf18a42af45598c5215622adc6290ab51e4e3d787a08eaf1ebc3ab46c38f5e1b0a3bbc7af0eed1e363de87b88e6b1ef439a46cd8f7a1b32009c7a700251e0e3d387828e131e9c38446d78f4e1b5a3b7c7b51b5d1c663da87928e2b1c6438a47078e321c1a378c7190de11b5638c86d48d8b1c64362476d8ede1db23b1c76f0ec51d3e3b7874e8e771dbc39d46d38ede1b4a3c3c79b0f191dfe3cd877e8e731e6c39c47798f361de2349c7c90d251d963e487868e2f1c5c3cc47458e2e1d12147c765051d1e563b287968f0b1d943c2470b8f2a1c2a347c7b70d1d1c763db871c8ceb1f1433a47bb8f8619d23dcc7bb0ce91e963dc86748f471f0433a479d8f7e19d2302c7a50c091bf63d186048d271e74302428f8dfa0a3a009c69300251a3e3478012972301346bb4b8f819e) (ReplayFast.packedGroup 6 0x1482668c4c119f121962478d4890c714d42ad485f8846123c22448438846210a42cc48f0a0e36a4428c52310931db43e84843891e36a422488378e961f32417c1df056d03f607e82b890470cb401347ff820a0ae23f4c4f30cfd07b6279845283b71944333417f886a138a08cc0d502dd044e08c8015022501fe035806d00fe1fa40ed87910daa07b417c82f5104620bc14982b901ce05fa0f6c1db106e1e3a0edc1ed00fe1fa417d81db0ffe17242e38dfa83db07b441bc6d300d601fc3f4806d03051f7e19c85608fa70cec2b041ed8fbe076c3dd87df0dde01c403785f90fa638c20edc07f0fd20bec17c82f503b61ffc411882f10c60a4c6fc82b703da217a3e9c1db00d601bc314862d10be208c2a08563039a07b412c87fe83b701fc3f487d305f60be417a87ff104620bc149822d05720adc177804303b6035401381710a9a0e642df47df80fe1fa42e4885f0c5237e443187bb0b8e0bec3ff407f9a5221643ef885100da01c471f875f0ec21d2c3c38cd1108610946fa883710be01fc4328d3b0cca2124309848f0ac20c8c22348378fbe2144038806d1c7e1d8439c87871bea3344421806b1c8e13f473388369c8f01c403687df10a238fc3b0878700fe21943178df910c619b433f4cd180e201b43ef88511c7e1d843c387390eb6216403f88650c5e13ec668810b104618b4734885f0f4a37e4431866d1c8e19fa734c5c90676114c30f856099a301c4035845b06460cdc1da883690b31f7c428806d00e212340d38cd110b1398621786689c9f10bc22947df9c9e13c433787de9c9f13c4337807f10ca18bc33f85cd0b9237d43ff885f0f0e398431487a28fbf01fc432862f00e201ac33f85cd0b9237d42e587ff10be1e443c788370daa1bc439d87df1cd139262e0867e9c47156470bc7770f152e262e485f68fbf039c036806b00de2e240c282590fd207443ef4b8985f60bdc3f487df8216208a172c74f0f750686327866480ff1f7c17281a1108601fc2468e1910a201b403884f909e620dc42c84951c7e21243b0842d0e722e223efc2e50342210c03f848d00e201ac22d845506460cdc71188370ec21dc639c83b480ff06844218e1710c60b942e0807f10b213cc25a841908aa386429885ef085a177c28d407f80fe0684421876905ca1dc43ef84b91c322144720c5050a453866276842f08a906860d0844f106d1dc617282d305aa393a0d0ce1710c601fc3e5877110be0b94313806d00e201ac19283b50e661ce43ad87a31bce214470c849b093e124442c87df109210d473081a10ffe1fa42e382f51c9220ba70cc62700d601c43b8885f064a0ed439c87a30e6e1d2c3bb82e5089a111c15685ff104615740e682ba9c2f1dc442f807100d637e43c7873b089e20dc734877110be113c41b8df90f1e1d8c39d807f0f960b947118b89096a129442c8da910912e26038806b08ae0c8c1da407f8ee2217c3c4807f1bf2218a03fc7891bea19b43ae862700da01c45c488591c321e3433f860d0c6601fc70b4e0d866e11625c4c7891bea3834336875d05ca189c03680710f1a38fc4288e610ffe19fc036806f0c6a208c17c82f10fd220bc116816b171138363ae873500da01c47068e409cd71c343ba85590bfe111a734c8431ccf0c941da4e6588461c342234e63885e1162730c2f705e6208c4178e5f85260ae272ec54103c6158a2d4c7a50eca16a272cc2110a8209ec2f54e558cae122a729c681170b17542f847719caa21643b8848d1ca61f7c25884b91092210c28384231cb217245c24e598646111c650c70d19411dc672a87709ca30cec415c42d08ad1dc642c82e500da01ac7298e590fbe1fa403481591ca2208c16882f91056060c09686d510921dc472dc507092a148a72cce53033e1f7a72bc33b08b5394e1728e529cab0b940d587df1ca70b544118e5183ce0aea727c8231a9a20aa71cc74b088d38be3d18cff8f0e16aa67bc42d08a92e162b0854110c615a40e685610a6601c4035806f19ee078c41187ff05ee09642d58b718eca1baa227c5cb17090c6625a845285cb0b94428831910b2039c5b8844f19fe1ffc71787e905f20bd4411882f0c6a19c433f84f509e6386441b88430ebe10943a5844b064a217c0f68b869c5f0c64694c1a710b1113e172885101ce189c036807100d61e943dd875b0da6379c0c2844f108533fe17d82f70fd2208c172885101ce042c07e88430fbe127c71c4b7185ca2144313806d00e237d42e6878f0f0e1ffc3b187a305f60bdc6f38d2885cb189c038806b05ca17246fa85cb0b9a217c3c78787106e1ffc39d8e2f0f450b9667f831910b213ac33780e705ca19fc03fce4f105e13ac3e9806d00d618d441182f905ee1fa43ff816b09c62dc417f850d00fe02d2727c4eb0cde0bc44118e4d8c6a19fa724c4eb1c91392e11682ee9c9319bc33f86351046354417c850108a21fa2172c6270f761b4c275862700da01ac3d281851b6a1fa4172882f02d61b1c28084e29c8f01c403585c50b86171c41b885f0ffe38be1da82fb05ee0c94694c7e91046042c4214cff86322164275866f01ce1084306842f086a210c424849108921d343c38df50cfd0ec62a085b885cb01b403782e486330ec4421849b01ce38bc3b4870d0892108c424844d064617fc3c48735063233fc71c88510fa601c4035806f0766))) (q (q (ReplayFast.packedGroup 6 0x1c4035882705da304a413c0c10425201e12685cd0d161fec2e4800b013a01c40358807183e30c441381bb03e208dc6208039008e09dc5e88c37188637242b88d88904f01ac0388c1f1882084c0288827188617d42b8807f06de163a413c3fb104309dc05a48078d161f941d2808f006a00fc10947fb849a18b43f285010fc617341d28095001a000404f806d00e201ac03783f3073a0e7c0128019062e137468f8c0f1936023c0608bdd00be1a746c8834f0fef14f471747f58aee165403f47e385f20bdc40087d50b9a1f8a3eac7e50cfa01b4038806b0b9a17243fd8df90f1e1cec3b183b5099e0c8c19287f70fea10bc22c80ff08a61f5425b82d5100d20062e68800903b19d436a8182903301c44258ccb10a51fb617882f70fd9205631687a310270be417b87e28ff30bdc3f8c1d104b11f8643382d50fc11f763f2867d00e201ac037885b0b8e170c3fc885705ee074412c86eb0dde1d6c39d83b506460c9441e881308a61fc425c885d05aa1f72409c06d00e2108421784d11099203e0b58f4c901718b471347f1897a215c19284b710791fae3d1873907651f962e487e50b9620d23f2c5cb0b9a01ac03787f10b82074417b883904b22dc46fc479199ba096212bc0ef1d59093633e806d00e201ac2e085cb0b92209c40788211bf21e3c39d8763076a0c8c19288131ec22074126881909a2332c210881504ab1294229424d8cfa170441385c9104237e43c7873b00e201ac2e5880f0ec60ed47b0881d0b9a1fac03787910de209342ab825905f61f94179880b064a204c191876d085e05ac22984e3091a355a126c5cd0fd6172441085c1104e37e43c587770a6e156c12a824d0eca18a43d2425580da01c4035806f0b9a17042e585c90fd6209c40788211bf21e443c786f10e76095c12a82f305f60ecc1da880b0fca0ff42ab85f51976327c1fa816b073d3d86036807106460c9440984b508a6108421784d110313d7e25884829ebb15042e185629eb702ec26d4699818a024226dc4db0d313c4e0db8f129eb3010c08b4f57864a39fa7aac2f905f6268a7a9c4f308a92f560a38bd49ea303c44214dbb818236ea7a7c91d124e0c9448f4f4d885e138a7a5c625062a152c0134cd58c7233543404f4989362d727a3c2ef06051a2e0e0868a865700cc2ab832a9e8b0fcc26e85168597163c2c582cb0ca604e27a1c1b904193136116825e97b32f6409f8c4c9e83124c24b849916213c762bb8f1c9e7f10942234e719ce214a260fc06b00e2307a79ec19b08ce048a79dc4ef0799375e02b80530c3e184c2454be3836e1eba136c26d1bad2f4e5f183ab17a5164e29f85628b1f164c309858e9e7318e43404f37872a16e2058c0b1003e3cca79ac1d10abd3cce2e585c10739136e008800509b53cc62e085f69e5f17242b04f2d8ba219fa795c0ef08993ca621184469e4f015c029842d090d3c9602a8051042d1ef63de87d09e4713c433f4f218ba215a2699c4231e4234cc6964f2181de217a78fc2690f5d1a9e09f86a68d331a640fb4f1d84e207da3dac7b50e85384613c8e109e3702b405585ea9e330c441cd4f17898e059278ac31f0c4905360a681329e2709b40fe4e77895614c473b8cd69e230fd42d8831f07393c3e3d187870b493c363c387609e173c2c786887b01de25aa786c0eb01e223aa785c8a9127a03b451e4f09910a01dc43648bf917e165c45e4ee580ee0bec7724f078ce219fa782c63b0cc53c0e2168f018cae18925cdc38117360e1277fc5370ab13bf62d28d7d0d013bee31c8662888717fc221855c9df30bec7784ef7872a0f3a77ac53f0ac13bce39d877a9de301dc777c7a30e720eda776c65709013bae28284ca9dd3174c04482609dcf0cbc19f80269dcb061c367844a8dbb005436e4ee38082024a770c4bb0cc93b7e17d878c9dbb362402f4edb80d2086276cc7470ea611a276bc0ed1d593b56324853d16e93b4e3158c91851a2f12604c4c10cc930166488c09074e3012648c3a907563242768ce710a4512b625681a09d9f0c942ac4ecd8c0a3b2e3a784469d93172433f4ec789fa0f32762c4b908a93b0e2ea86829d8301a4258835f07013afe31082b69d7b0bd40ae86750e2a2eda75dc0e703291af632986bc9d7313cc2518cf69d6f19d436a81849d6b14dc2ad4eb38712132a758c49d1d5f10942244ead8846124c2244eab8c96047c24980ed08d234cc2244ea98a6e08741c485aa9d4f1c1c3a84ea58f0e1c4a751c7a30ef21562750c7870b4d3a7e71385a69d3b175474dc6950d052f161798bc49d3314142664e97886a139a74ac7930f9938d671a879c9d270b942234b5d8c4e2d72259c64f09661992748c5d71d1f1e343e58e84978b08745e241c7838e07243124e8d8c4a07241774cc1999612542818cc09d1714b428c4e89873a0e8c277817e8edf01c41ef876e820307ac08082ba9d0f0bb40b74e858c821a0a741c1bb046939de0298e769d0310d42284e7f8a6e157273ecb65042539ee1d483a717e505065fd814117cd39e641884cc9cef015c2414e758196030c5fc46d78b461b5a739c043022905862c3820c819f065c06781609ce31db43dd4e6f84ea02d26d8c04b1b6139b602380269cd306d4124821e9ccf1524723c6550c4938c62e9808304c137ee1f2856f069d37d606d81389a930bb438d4d29874e) (ReplayFast.packedGroup 6 0x13e419b866908b212e40874f038f0e37ca77bc17503293ade21187929d5b0b3c5524eab886e009a703c44d088e0abc22142cb969612342488b290ca61204241861f08720b2a4acc12d1ebd020e533808314c120f60ce8114815f256441e401f815e007c7034e818ca61202739c64f0901209e29e8641104d381e7038e39882617ca71bc44b0e9e1dea703c3f504ee381a713c31f0622158270ec1c90376158a703c23d004a0e8a6ffc425093633fc6df875e9bf3187c30984808dff1bfc3414df786723bd26f3c0db02e1372e30184489b7f1d2c15684489b1336245a44d9f99fe109424d8e368107020c67f4d958e82061a6c4cce519fd355e0f182629aa7055c0d74d358c9e12bc2404d2f8c9a162a00fc0af003d33fe2128eea99df009c1508ce18872189265dc4251bce34d42234c378a6e30dc2ac4c9f8a122caa64ec0d30599313621c812f1ca91cfe5a9850516910eee05f873e810714dc67f8760803f089c61e83a3003e0c440418c4d077617da626cdef07a1020e61e8083016930f6204885387ea17ca057c0af10a5089624d844c815f30f404483931b2a098c1128c4d02d202ba64dc2f11bfd313604484ef032a138c0cf843d1ce6098a057c1e1015d310e317867e987b13bc0b58cef09c530de70b85aa984705ac271860d0cfd209e6118826985b1e4c3c585aa90a7214c61640af847a02bc0134c31897a14c2616c4ef09c61834337867e98531e1c3e78682984b07bc2b34c238f261e2a60fc6270c56290a60ac2f105f2255a609c2d1154d30465a982d11555256617882f912b1303e3c687ab1df530366fb8f0498071eac3314bdd84ee17d2422ca3d148220fe314884c8fcf204442287e7107e18b417c884c979b0b4458b485385da214a5d9c2d1129d2d8e13b85f090a70e3c42980ab047a00840b7486785a22a3a430c2d112a5217624a88e490b70b444a448579c721e2a429c2751d0e006c05a484f85e2381a426c5371c5d212e31582f901e23ada423c49b091e293a41eca2305ea2502416c49b093a22ba3e1c0d30f85208605f82829033066c6e5481587ca367a03cc0b900f1204e1348b628e3f02ec38f480f85ea354a405c5c71899201e0cc8f168feb13bc77b47e58c663c0a3f1c4231d551e6e1ee879a8f33013c3cc46eb89e60c6226fc4f110311346276880e82c309ec0b043b189e23a021a5c2f1100d09ce2e183b0849b16cc697418f84e63382062c03506fd027e3f18839011d02562e08094813b0bdc12c86f10c5a19d204ac0c500da01ac03884df182601bc61385cd012a02cc04f4095831e031426f806b00de01c461385cd0d16307c2e4824d0dd61f9433e809500161fd41a5809d07fa17b41d98c43188230c43998db50eca13445d78df910320bdc405434b80d601bc038834a8feb031426f806b00e2173412687e50fea02741fe83b30e7220523fac06b018a01bc03884df0697309c2e6806d182602ac04fc2ed047102760358071013a30f402b809f0be90276035806f00e2309c2e6868b0696307c038806b013a2f44028809f1b7e163c03f409f80d601c40378821184d027604a809f013a01c40358bb309b51fb61cf839d085e0c4422c44df89be1fae1f4884689bf0314037806b0cfa09343f283a5031e173426f87eb0b921bac038839f073a2004012801906221fb40f88c23182e1fd41fe83b3185e1ccc2ab8db51017201c41647f58c5a01c403785f50baa16a23f5c06d00d61a2c22880b307ea0fc411b8239004a07241d0816b09c6303460a8c110c2a1fd2228c39f073a009418e84510475137e12685cd102609343f2862d00e201ac40584df07fa1faa26fc24d018a063c035806f185a1f941d28c2909be00641ce83f1184a20f45e68039006e305c1578bee89bf031412685cd0fca0e9426f884787ea17d241ec095000220f402f44df80d601bc0368c0f0b9219f41cf839d09be00940118311062e07c46118c1706fe01a4617810f0aae2fbc22c8f0a907b0254006809f00d601bc34e86a51b221d141a6840108ce117c28e8c03185605446884839802e006441ac23701660e72405c24d031e173434586eb0fca0e9441a80b304ee0e7418b880a906b1a2c3f283a5046e00941ce83f507e2202e038806f0b1e01fc40588278a7a16aa0c5c57709b5031612680c50186062a268c06d00e201bc3ad87651bf216ac42785ff09a1062e2e687e5074a0244036807100de209c0c58c9c904f0e94047803f006a1a2c109481982d61392062c24d0fca0e9440c80ad018a03041ce8311062e0dfa40cc7e5074a17346ea808f003200d41ce83e907e20dfa400c67d0fbb05ac3eac4e30ddf188c17746eb8fca19f4038806b00de20042e482f710c2074412c86eb0dde1d6c39d83b507660c8c19283fd108e1fec3ee87d508a610b42178818900f01b40378dfe8ff719f470d47e3815602b411b87e1804a0e720c7c24d0fca19f4036807100d601bc28087e3031e20042e4886103a2096437586ef0eb61cec26783b510a60c8c1928847085e114c3eac4b9096e1f820c7c24d0a021f8c3f283a50c5a01c4035806f0b9a1fec4038c27031e073401f80930cea38743ea418f80de01c4652806b184e1f942e683a5031e024c01e8826831f01c4037806d193a01ac613818f104f0abc63148078ff617343458807015608dc11c81bb00da)) (q (ReplayFast.packedGroup 6 0x182c303824d064a18e422883af07fa3e6c2d4c6831afa1692228c6390e66334c5c28682849b18ac4c982fb1f123c3c0e9c5d50b1506d63158a2f133a0bec40e417d864a18ac3dd879d1e1e1cec3bb826f076a3d5c03b8075036a074c734417b906a20e404f845082a7007c41a8e1d1072027c0bd817d02a609344b784f108a305ac0ca819f0229093610d83871846247c4b582f7107d054e00f88351c3a20e404f8f77126a13c4228816b072e0fa40ca8349022a054c0aa837c82fb05ec00f88351c3a086c0be862d05f216a4316868b04363ddc1c3824c82fb0e1c00f821b106a38740bd817c8b53276c56f8fab1629093617c883f0fee16a458985d50b1d05f64ca82fb108905ee00f88351c3a1a2c10d8f77070e18ac0bd8c2302fa09344c68941125625844c382f7064a1eec3d1874f0ef23e14703424d984609345ac862b186e37cc41f878f05ee1cec48e8f4f1f6930de49382f71c5e16a43fb85330baa34bc4c24b5992c6262470b892c90af1ddc7ab424d8c5624cc48b893d064a37cc3c5878f0eee1cec7ab83b504a23ec20becc2302f618ac00f88351c3a1a2c7bb838702fa25044958961130e0bdc1928fb70f7505f610d838702fa093427882fd176620fc17b82cb85a22462126c62b1e0e1834303860b09c605ac126883f1be60bdc3c58f4f0eee3bfc2cb85911251093649382f70fee16a45ac898482fb086c0be84f110ae24f461b8597127e163c329824d0b2105f6783860d0c0e182c271816b127a30dc2cb8591127d05ee00f88351c3a20e404f868b04363ddc3388177022e0b2c0bd817d01e20be43158faf1f760bf47c383250f761d3c7c2844c9f0f273454081d118a30a2468a417d84360e1c0be4b3185120aca0d0c3f5016905f607882f90c5621343dd8e2f0b521d3c29985ff0a7a1754224848d02fa13ac6288d2f03422cc2628c58f16a905f63388c431e0e27f457a807716d505ee1c38fb90c563ddc1c38f87070e0bec7aa899d1326310c6f9832509d6135c3c5878f13361d2c39d83b5075e05ec0be8c510a3e11327c3c5a91c5e21342ea85331f0e34bc53342cb8d16086c7bb83871f660b2c07882f90c563eec7de84eb1a6a0c9416882fd1f2e2aaa7decf070c1a0bb42714fbb93f63eb457942cb81e20be410d82ca9f0707447ab42cb8c5621343dd8e2f0b521d3c2ff853d0baa1124246849b1f060b2a7d9cfb31f73268417d8fa89f673ee417d8fb29f7326744c983251be61e3c7dbc73b1f6b38241d74fb38c5616a442685d50b1e3e1a7d8c5a91c5e21342ea8533127a3e1c278816b0b2a18542714e178a6e0c946f981d11c2e15727d7ca0115f23eac5ab4fad8cea01dc36a81869f5707443c8c0770f213ea63158fa8906b008401188349f5326845328a33064a3e9e03b8fa58f761cec1da4e1d9072389c1ce8e1d1a153e8e4d08a33103b01dc40e4f99807e02323bec77b0efa1c1c3a78f9905653c162cb8f0489ab08242c8401f803e308c26a86e584be098401f86e501193e7e0f1825e9f33180c225484b82b6212a7cbc7bb0e9e08927cac74f08993e3e7ab8ef307693e2e28386c69f1328bc5188f7d8bae3c3a7bac2191b76098a26ac4d5003e2f3640f8e270739207e1f488528fcf10f40b684e289ab0e1c10d8c2309aa1f9c7c744d589aa34dc7c544d589aa207c10d801f18460e1c5e68f75131a218617e886092f312342488f7d12f13dd626a801f1846207c1c38f7704362f347c483250c5a0be407882fd0e023dd455b82890f760acc39d8f969eeb18b419282f901e20b447cf87bb15661d3c226844b091a3dd42108e809f132be469ac2fd05a22a025e6c62d109a37cc17c878b0f1e1ddc39d8f9912c625d617e882785a2251a26ac81f003e3ddc6118671104e2c544c380f105fa2abc1688b57188634dc27584d516ca2d345e687050e9e25d25e6c289130e0be415981cd04c636ec10b497590be34d45994827903e18b410d801f1eee308c1c3882712d60be417e8e2f0b521fdc54585330baa2c4c6978bcc904f207c316821b18460e1c7ca82fd1a6e3e2417c894f130a0a24413842312ea12cc167887a9f2b207c10d8c231f120be44c48f9185fa2eca7c4c62d070e3e2240fc81f1f2220447c7c2271f1d3e4600f8f951f213e861f4839c9f2320947c84f7d886a3a0239ac7350e1a3df27cfc5350b2e15643b9877b19a61cec1d78e851f3b0ff47cdc5d50be53e5610d83871be61e2c3c787770e763e547ccc3251eae3e5e1da81cd00e6098a7cac227101a3e3a7c9c5d71d09207e113881e9f2317dc1f480cb1cdd207e40f8f8f8bee3e361f48d4e9f1717dc2f883e90d613e265c285a89f0f29943fb8a629f0b123467c4b319696123c5984f75891a3dd47c1c4eb083214c2172c2e508993e065a7848f16693dfe1928f2890af24cc49e8937064a37cc211849110ad30de499893d064a30da7bec44d02fa0ed27bdc6530b153de62838ed09eef0c5c1f8839c9eeb126c2488b2d109a2ca201dc37b00760e0a611c67109e2308a7b9c49112e53dc631c864116a90ef62488b2c803f007c1de4f6f8a6e3db6683855a877b09841de85f69e1f14dc7874f6b999e114c22a831101f2009a7b4c6430a121f1a7b3c2d512113d961d183e907a13d8e16a890c9ec3141c5904f178c4e18a45334e0d89f23c5c06a8e0c9e2f) (ReplayFast.packedGroup 6 0x1b9c3c18dc684df0c943158f0f0f4621343dd826f0ef21d3c213478f803e17342e58801075e16a417e89a505a234dc4e74697803e17342e58801075e16a42e482fd135e0b4469b89fc8b5318ac04a85cd070e16a429b878f064a1a5c4948641036a1e2c3bb85590b2e24b40ed8d3b123224841448eb68d2f0c942e6867d05b60e1c07882f9049a01d4192862b1e1e1e8c42687bb0bb2175c3bc874f0ffa109e7ab844b039e39a421384290d2d1e3e31585cb0b9a272c48e85d705f23c3a2d4c62b0b92173449389f905f21cf21d7c01f0b9a172c4008f770b920e1c2d48f97075e298c7cd8325108a09446f9824b048e3e3a128c3250f161e3c3bb873b1eae09441da4f9b870e0ebc2e580b112660bec7cd4fa5945a141c5144f9b8c560e1c7c4cf0f0baa3c562c782071f1a17d2531ca2f127a0bec03b8a631a6e299a531c62b0f461ce41da83b306460ff41bf82d300d222a21d7c3af14c63c5449f87cf836a1e1c3e78f9294c718ac2e585c912660bec7c443af8c56172453183af12793e5e2d4801f0b9a172c40085c9070e0bf45018a0d125e3c5617d88448b53007c78a801f0b9a0e1c2e4899d0a6e19147cb85d50b513e5e05885f507d2369620e8e068e6f17342e4899d0a6e36944cf85a50f161e1c3bb87cf0ab2165c4d187371a76266c4cb8f4f8a0e1a02400c67d02f6200239bc67d0e6d3c562e682fd131d3bce14486490d253a4e24d8a5c9ac335842b04e7385a20bf44a44e1f93ae3df44ec4e1d85a22a223f3c5070f8d020627787e7071e05ac3ee84e30c3e188c690856704ea0d1411b8081003a39ba70bc6211a41382e32a82cc9a8318ac749483d8c5635043dd401f889e007a040c081107a0652628cc51156d381e17f80b49b97372c1594d418e9e095a618c5d714d52f362eb8a5c863f0ed4779855c82fb01dc61841539e52293200fc1530fba007c0be831f126a247c6a08bcd12d535061c3896f0c5a0bdc703431f803e05f418f89db15be01dc52083870c5a0bdc3dd873b1c150c7e5e6831e875f0bec39e431f82fa007c1c383af063e18b417c87a30f0e06d46a08e07970a3c3a6a0cb17162734dc5894bb387660ff42fa431f932a289c51e82fb00ee18a418f43af8c4e0ebc17c87bb0e7625e417e8c3700ee0ecc1fe8bb31a5f0b445454c3785a229da5d9cf0f131717542fa497985fa209e16889a6875f189c4ca8a27147a0bec03b831f9e1e1eec2ea873b1a820eca0bec1530fba3ddc00f817d075e0c7c4b0892b088e2f344c3444785ee07441928827131a18ac3dd879d0e9e1ddc2ae85ff0a6a111c4c5848d1715209e31587bb0f3a34243a787770b2e15744c585ff12f2111a18fcbcd063d1ae60da895e863f007c0a987dd02fa0ebc1c38827075e18ac7bb838717660bdc3d1878705fa0c7c4228989036a34dc4c2431f8c560bdc3ce877712ba0c7c4a3853703a2110c14486b8976719c41c38927125a310c26b82fd186e0bbc48c87cb0c42191434185d50bae34bc49448278fba381c17b82fd104e21145d94e078fba34fe17e82ca986f14dc3c48b850b490ebe5e68387075e2502557c6170ccd0ebe499893d064a14dc2f885f70baa0ff42d28e33075d2116192862b0f761e74426873b0eee0ed41248f568fbb13c43ee417d979a05f241ac2d1136505f600f817d106a3ddc1c38aaf01e20be43158f77070e2d64422807718622d5c3dd873b0e9e0ed41d9832307fa34ec1bd8b33091a34fa618c62b064a3e92611c31d1e292d6631589cd13f6280419287bb0e9e1134225848d0842108c73989e4955f03c417c862b1072211403b87bb0e760b441da832510970bf4557484595e60bf47c3483981e20be431589cd13f60c943dd82d10e9e26cc226844b091a12442108eed13c920d61c389a105f62f347d4417d979a05f240ec1b513fd1cf63d187870369074e16889a482fb05f40a9801f03a51cde20c8c30849b03c417c83b50e6e1cf43a586d50896387c210815b09c5074e07882f90c5619d436a824d03a61fdc18fc62b0f461e1c3dd874f0cea1c1c7bb8387036a11440e88f0f0566175430182890bde11241f4848d073a33e418f8af7150619542c5445195ea34dc57841d385f218ac3d18787070e11440e989fd036a34dc4fc41d38c56074a228c7a30f0e3ddc1c389c9139e3c3c0da85d5139634bc2f7831f1f41093631582f90f761d3c33a87070daa03c41c382d108a2135c1778299049a1ccc53e87f780ee061a126c62b0499114631582f90cea1c1c07882d10f761d3c1c384510e660bf453e87d500ee212a39ac49109362ca2399c62b03a23dbc15986030cc21122228c62b05f20b4417e824d935e26940e9c32503a505f65e6817c836b14f42eb85a482fb054c7bb801f070e05f40da84d705de185c31082990c56114429b824d064a074c17d8f55131e19142d485d50bae34bc4cf445194ce267450682fb1d2219143c68a630f963b0c69741d38f763c3c39d85d51a820eba0dac17d003e19c40da862b070e1eec39d8c4314ce28d44d1832500ee0ed20dacc431ea905f60a98f77003e0b6c1c381b509d6135c17786170c42074c126832502fa0bec4cd863908a2126c1d7873507fa1f2c76185ee82fb18ac0be884c83a718ac4ce863905f61e3474887cb14c6074c34141b582a63ddc00f83871e0e1f540ad81b50a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x28cc4d08f1705f63bb2430c63309da3c1c2e684d110c20be417b892a90c318b4276842f09c618cc78385cd02b613441c3886115f226347768a0090c3134443084ed085e138c0ad862d0c6613b478385cd085e0e1c69a82d10f761b4c39d83b505fa26ca6acc5cd1e0d1dc617b81d10ee1347e2828f60816300240588c0d896e33e2578cd310c020aca496c2f7125929f60ad8685106238fa4fcc5090a0a2cba4d8c537036a165c7114929924e185c2c549279a3e0bba058c0b10fd7002415587ea903b0b5445e45a985f20bdc49342ab8c66172c27c8f0684df01a41bf417d8c061cda058c0090c660e1c21784ed09a2138c0ad8f070b9a17242e582ab01623c5c4a18a3513463d5477640b18556002421784ed0c663c1c2e485cd09a218b4058892d13120bdc0e885370f3a1cdc14482fd12a902c631682ab001213b43198f070b963ddc05885cd070e0be42d4817d0f463c3c3c385d51e2a20720bec009055613b43198f070b9616a417c862d070e074413785370c5a13b4217879d0e6e0bf40be47718f3a1cde698877705663adc2ae45a985f218b421784ed0c663c1c2e585c90b9a0e1c4fe8af500ee0bf455882cf121e12e422987a306461dc2165c2cf15050aae00484ed0c663c1c2e58f77016213441c382ab05961f3c2d4893e85970aac004842f09da138c3198f070b963ddc2e480b10b9a056c1c382cb125216a431c85cd0e6e267c1918e69181924a61c38009085e13b4271815b0c663c1c2e685c90b960b2c3138f7701620bec3d186751e1e1ce436a85d50bae0ed478a8a30876b0bec76542cb8c4e26747398a2f05f60ed2155c0090c6613b478385cd09a226c417e82ab059516a678a83f50bda17941ce80b506223562155c63309da3c1c2e680b10b960e1c26885c91f220aac3138f7705ee3e22155c2ab13f224a2155c6270bae16a41558f0e93f307442d482fd05a225424d8c00905f2189c31984ed1e0e172c7bb85c90162173421784e302b60e1c3d186750e721b5416889b105fa3e244d78ecb14f926c63198f0705a2189c17c87a30f0e06d433a86d50e72172c2e485cd13f20bf4578826f13612bc61688a7e93f32bc476589f884df0be413743b58f4619d439c86d507693e5620c87fa8b53165c2d481b49f1f15140ec85629c1b002421784ed09a238342714f7d8b923bd2776c7bb00ee1b4c39d83b49c1b172c19b8e0d0826116401e83d09d9701dc1dac3b5030a3ade19180e708b139ce5178077133939a624684529c4f06d45a84e1f89da10bc0238dff8086116269fc4a51dd9349e2e48e2699d717242f745f38b9a17ca665cd271df530de2d28d7d1e710afe24a82be981b06d42cb8c0c971706d46be887096b33b2c3bd4b1383a2273a15fc50319961d7c3ab8793057e11a200fc2d311510026004801f0b961fae3f5839e94c72dd41448a7a930f18e467f850509361d8c3ae87d10ed226163408f9d0a4125d631c8f4892df0c946a049618ce233aa4afc15b04360bba4aec7bb16ea1d3c154844890e3175c3208680907310946a0401f8012007a40fc2d11359200616889aa8ffb0c94735401f889e007a3c7ccff0a0a1b9e3b187d11aa10ebe17b83ae8d7318ac67f8dff19c91a5e2218b7488a301a41c1444793e233fc4fb43af83a23dba00fc81f073d0026004801f0b9617242e6867d10020ebc2238adf12de276c03b8b1503a20bdc31687a30f761bb4369825904361f540c1c15b0305111e1d7801f0b9a172c4008009088e17244b585cd123e0bdc1c38e7312e218b478786670bae19344b64447888e0ebc17c862d003e00242e4838708a21a5c13782f90b962b843168f0f0cce175c3268adc8d2f0be431685c90b9a0e1c4ee8d371c3d114617c862d162e1e943b281b51625111e1d78009003e0be431685cb0b920e1c22384510d2e09be03b826e8d2f0bf461b45d9883217d22d4c78b0eee218a228c5cd12f1111e17e8d2e875f007c2e685cb100200244ca8a27126a0bec03b85c9147a18a452085cb144e0e1c137c7a31e1e1ce42ea8bb2843f086c6f9417d85122a0a004c01f0b963ddc2e485cd070e2004004817d130e2504495844712c105f62e585c90b9a18ac10f8fb901e20be413781d102fa1e8c3dd879d0ef21d3c69882b30c02180c2ad8449091a198467c8af882fb0be40be426f85f203c441c8b58843f18ac5798a6513f601dc07882f91b2900261c383af00120bdc10f8845003e17242e685cb100209bc1d7800905ee18ac1c387a30f0e06d44c28f911a6e2622137c21f075e09bc00444278f0a1c9a137c07701e20bdc3158d94843f00241d7801f0b9a172c400821f0b92172c1c3826f084e114469b896288a3172c4ba44278b92172c4ae81d10a6e0bdc4af86b90f1634c43bb82b30ab60a242cb894703b6258a137c95d05ee0e1c077887104de25d44b184c1171509be3158f7d12bd087e1d78009003e172c2e4867d070e087c07882f70c5621343dd821b0da61f54126c15b0301087e17b862b070e1e8c3c381b508a20b4417e8a7c80eb180c1594009875e007c2e685cb100216a4004801f0b9a01d469b892c812b3e543bd4075803e173469f40098d2e1e3c192801f0b9a172c40083af0b5215ac33e809505b60e1c07882f9049a01d419285370c563c3c3d1884d0f7609bc2ec87790e9e002410f8559089a) (ReplayFast.packedGroup 6 0x199a694c1671a4705ac4c2480d86ae0c820c6c7690f9620320b3c18d02ce0a4c6b2481b90363ac267fc29315ef0adc15c81891a412b7e21b8624873f0fa41cf4aaf8a0a1094149849b130e1f346a849878e96206c2244985852634845c348558eb6133240dc0e70571205e1ce8019102304547ef46e79356277c7e9888e831b0634373480d8c86141c4c246ef8c5a1f1a020cfdf00820652373c5c9155e3a621a2c5cf06890636338818d1d7516562e48b84836b0ce41e34081810206d40b3433f8f1a1f2c34341b582d613c40da422f87e60e720dacfdb0b923cbc74c833f065e188c14f82a11a160e74273417b82d613c40bd84e482cf08bc0b388170369059e1178167105206d631885c90b2a06347834167810208bc75b8167036a1b9c2e482fd0dde0e244c346ef8b92126c4068a030b2a14140ad8fe91bae3cfc3b183230fa23df44388a308dcf3adc5138811071214142ca815b0dce38fa0daca41104a28cc6ea849b0b9216544c3815b1bae1d7c3ae874b0ed234a479f41679d6e28ec2128a5f145a0e2452f881b0b9216540ad81671f6e1d843c381b514ba3df42c981d91dcd16562e48e991c2e0a7c1508ee6899310342f7422f810208bc2648b411d6e2c242ca849d033e240a2cac9f105ee21545a4862d0c6219c42ca8aa50dde10842118b271fba14fc32986251f220a847738f7c8ddf0a2431682f71a823b541918f7d168d165633882991d222d1c72384211a820c8c7be44c99d6e132417b89dd13ee273c50083890a0a33fc2e48b8b0ec227fc39c8ef506463ed2264cadf1a46362424684250c5a1e9466987bb0ec6389c2478dd709921eec3b18dd702b63dec14c82ef0d163f6c318867115d23a4432b8af70c4a16543774e279d6e1e943b287bb0ec62bbc7f0838919d2056c71385010dde27e26c4c62d0f4a334c3dd876316a6127424789151672375c282815b1b123ec66a38ab69b130a6432b82ef0d163552691cadf0c5a1eec3a784250892039c41c83230f4a1d9466987631a4636246eb815b1fc60a64264c4c91ef70e2467f4d8995de0e247be8e269a4720e43dd876d16a62be46c485051a512b7e75b862d1fca2c42117c22f14fb0bf4419c2d105aa1ae60cf88b8845f02041178a7d10660bf47f38adf07121ae256fc2f7106920ce53e862d10652b761af8f7a8ddf3f6c1af86530b22120434586ee94fb0bf40cf8af28fe719543f948678b92164a41dc5c90ad11fce1af8590845f08bc41d8eb705fa219c1c4862d0c7214147068b8b05ee27643f985c91efa164c19f832f1f6229f469148338c720ed2117c83b1d6e18b44e082f70f4a334c4198adf0a0a21c41178adc90773adc31689d515b60bdc3d287651d6e2c3c1c4883b036a2c34117c5c91efa164c19f832f045d3fa631f874719a6394a7f3c2f703a513263168af9150638343228505051213242d086809fcb2c747df8ae09fc73f6c69089270ace005c33e8fde9fc32bbc7ec8b4119b62d4a7efc1950186023a74ccfdb1a42158a723c6310a7e391a6ebc4251d311f7e0f48568879f15140ec85668103173c04083459fb61f7a043cd19090102062e7808102d6021c6eb87de810f13f42e78019010e0d141e745958ca6145c23983fb0b293f763168b4913e22d1c17b8e909baf059c0b585450a86342c6eb8fb099eb2e0467a4fdb8c4215144934fd996821094588422f83b23ec2040c22f1d6e020427e85cf0a320ce47ea4fd79b52351c54e4fd587da0e3c1e340818b9e020426f4009801210fe1f98518845f0ce421f41cb803a072c11780b49fa7141c6994e3d80a601440ac443f8b9e3adc6fb8e3d033e0bf42618659087e01445cd443f89fa173c1e7843f010e3e447d84fd185a2221221fc61f0c4610fc2b381671a4137562828a56833b13ec07f819d1baa06527e7ca59092a29127e6ca091f970b4c4524fc994160b4c4534fc78c7e18f45034fc585263f0e08582b89f83141c2828a449baf145c6eb4fbf871238327decfbb114e12645234fbb894212544514fb98346023a7dbca51145a336c52f4fb39132125c4f34fb19f52009c7d7c167124d3eae4f88b7b13cd3ea614f82a1004d3d9600b808e879f3d941e74fa3953e29ec3d2875b19b53e7616882d511813e6e188839c9f2f0b3c5564af385a22bca7c8c6310ce20a7c2a286249f1310b427d82549f0f10b412a4f6192063414593492b8ca624aa7a5c7bd0d013c5628386430d2b1a543404f0f8a0e12543de8f389ddb0b544444ecb89f603fc25c845a9d7717246214e178ac2385c2b44eb789f639ce31885c91e0d39a619d8f7c9bef173c6fb4e0d8f4a1d6c2828eeb0bfa1f1a69ac2d511712bce16a88ba813f13c40ca809f071e37b24d9c62d0f3a1e8c69886ed056609640398eba8fbb37941bf417b89e21f740bd85cf010124ae3388027053e3d2a470c1d11a1121fe283852290c306240b847eb80121faa1dac5050f8d002600484ed085e138c0ad84d1016218cc338838710c238346ac82fd1886172469a83b51282268453282fb13650ed61da8953059e21fa1dac2f90c5a13b421787bb0da61cec47083b512560602470c2f90c5a2bcc47080eb1f0d388e55582cf121134d625d8cf8936718a47d1492b81ce03ac70c84bb112d218600484ed085e138c0ad84d1016218cc1c38e0d1e0e17342e488611282)) (q (ReplayFast.packedGroup 6 0x1e343e582fd1f61020e17e8537001218a40bb808305ee07443c686750f4a1e8c66f87cb0e0e1d6c3bc8f9300f6086c77a8aa50512191434b82b280f7074431482f70f461de473f83270cea1bc41d787f104a602e403d86a90f06166a041c0090102284c52c808302b620c2041c50505de086c0418d7d0712175451a85cb1c7105ee0b582ef0d16249c69084f102f605ac17781c909e2068c0e5838f09ce18344b04cdf8c523efc3a681d114b12d3632b8d5490370a4c31a89850012206c5a98d23170e0734690815b12c22bbc7f08d291ead206e17e89851a460a4c07e800910362d2455b89150a0a2d2e24e8b4b0ece148a5a5c50519a6351a40dc009130a0a4c07e863516962e1c0e68d2102b6375c3af87770e963d5c40d896111c52d2e00489851a460a4c15c829301fa240c24e8b87039a18d4073809512c22baa04ac325012a3d5a59dc4371ccd20c62828dd71062351a592c505120526160048b1113ba26145218b2505ee18a43228b3b161214147f2878d0f96172c7294b3b83a218a43ea49b38f9a36a23eac4f102d6191414482f713661f1c10d85010fa926160048b111a462c244c28b2585fa2a424c2cb1d130a056c28286351a8e1f2c3ae8e3f071225845704b1f85a22922128c2fd1c39092e0348380848f09442d5824704952a6e1688a9a95f70b445494ae58c522b9429b8a0116920bdc6724ae595f60bdc7d58ae513692bee3ce87bb18121d8c5bd8aa495cb30243af474d8c521d32531c41d0be9209e0e8882693e7198c66f8eb493a7127c24888f2857f0e2415f49618b9625824d5c75708d10d161c38df2813f192c144860480130204004834505fa2a9c04f8b0b135624147e282cf14b5027e04f862b068a002404082fd154e2d344f98b3b084a33fc52d82f705123b5469b8b4a868b00241a28cff14be0bf40cf8e228497092c18f43459a76027c29b862900120bf428a89d319fe2bec3f5834514c6278454a8a4715ca0744322828907121e745ba884508422bf427d873694c714dc3148643085614246748a6314592c1e1448b74868b0d144f082f7148d0d1617e85370c5210ac2848b1f145a2c1c1c489ab13de0d1258fc42b05ee271c4d68389181235b2583c99b145a28ec1c48325099609443af8df30eee091c73f4afb8a6e18a452889e9163e2a7c57d81d10c860a2459284fb160e2dd2592c2890c521e745ba88f9160f108c5834afb94a20bdc4f4495f85ee1e72426c6430856142473c86848dcf00847d744df92be213204fcf7b003b0ec42888f250ce5002669d867101020bf404f800919fe007426f8eb70dcd27ae55082cf11fd1b9e68f86ee89bf347c529819f13d5007600e8009813e002426f86e691f30a243148c09107f108439b46e785fa1b9c4d5883f15c62a6c16788f895c718a47b7483f8c521b9c4d582fd0ce220fc7df8f6f1a7a235c1678a78907f1b9c4d582fd107e2a4c16788f08dcf2b8c314878d0f962bec17e878d0f9614143734afb9b522c92571c6290ce21e343e58d3d15c614147df88711ede34dc5734ae38c521e8c3bc883f13be2bec7c18ae2907f190c2838e9889bf05ac6f7862305de086c27880090c52027c17e878d0f9636a426f89e51536074414489b289bf05ac314878d0f9636a4177821b107e3e4c1c384df0a02351c69b8a98935713ec4d54c098512192c3c940098c52027c17e8cff1d4200247e087c680130bf467f8ea10c52027c00484df0a021f1a04fcd3b013d19ce0d18e06813f02043398cff003a347c04f819f05fa19c44f582f7135e0b3c44949eb9492299450688a9085634b43aa875d1dd60e2469e8a2e813f294c17b89ea803b020417e8eb719fe37bc30a8623085e10f4604816b124e007400b82ff05de0454332809f091a137c2808a2a8ce719cc67f82fd1dc20bdc2828f911352191474c4f918a0a190c74c4ee185fa3a842828e9999f21234515c8510d0927be6fa8135004227b6150892693a719c469e49ab9dc2185474c46e79b52351c54d46739ef619cc17e867119fe3e444f785371a7a1b9c27d89d305ee277c4d58643051234dc4f688710f961e7c21082cf1d32223a4e9c999145634dc52a88711716175c3e587d10eea1e243b68e27048e39fc1d385248dcf067c4e987550e1a1b9c7daca45147228ac723c48f1efd34f627e8e4693df295c17b89ee93a73e4469e86e785ee1b9c4e94d3d948a28e45048d3d11493e463ac82f71f813dee0b584f11bde2614311842f124e3dec0bdc19f02f53dee27886711c8d35f67138d7d0d0d3dbe3c687cb1b513bfe1c488449deb1414177815b0f8e17f42664ebb8c563aea76cc1cd056d3aee282833e99cb33945bd4eb78c86191454b47598a0a1d62750c6430c8a281a74cc0ff09761152746c5050a0e23c2614cc291c4d391e2e58c429c4f14dc2d34e178ce23a344934def89e205ac721843f887e139a683cd071dfd37563d185371d4132ee19b8eca90af10146f7474d90ae1e7210fc389064a3cfc65d874d02b61e1c10f82ee9b1318a41d74d298eb61dca64ac31b06c9205e3148f6e9023121424383f70a2d0d165058a47114e047c2848c9482f7005c010881082cf108c76c408182ce05ac1a28d2902ce3adc0bd808102d63f6c27886310ce2362432784b3086a144431284e70542205a6c4c4f102d614641f984e70c2a) (ReplayFast.packedGroup 6 0x1444067810909be13ec397880509951cbe29b86f18c521dc226fc4fb1052132e2528f6a888f14dc0418299050e188c31480091bde111c4da89e713e2192c281842b0f3e1d54696819f1131111e004862901060a1c14982990a6e01ec3118def088e13ec3b844479426293c3258a590a0610ac3cf87551a5a067c45740cf89f611640ca83c30fd9020e00480cf088e020c2658b5309be34147b344df888e033c26580830c522cb44fa82f7099e3da459f44cb85fa020c26f8d050996033c579844689bf020c2658447019e133c17e881f0c520bdc1688a95153e10ac1558a7b1f460e2426f44cb819e002404184470996341448582fd1f2d132e22380cf001227dc17b8083099e2d04597842b05fa2ab432585370c522c1a128c5cb066e1cba041c447019e01ec04182d5033e2422041c08300f6111c06786a90de1020e041853700f6111c06786290c7209443a482d509951d2617b86f185fa207a265c4cb084a2572265c19f11f911a62a582030b2102c60588d0508d102c65288629148e14542158509055602c45168ce90712132c65c876104863c0a267c17b099d111e57b84468c1b127c0cf88a6888f033c223819f08d3229c16982fd1415111e067800902fa29820cec74908d105f67e1807a819f05f430680cf0de21254250849b033a141415889e5112e34144ed42b18c7218a417b87c6833b05f4378849b0942033c30686a9033a0ac4682897885630bf47e8419d8a0a128424a84c50c52168428a888d1d9603fc65d8323033a0cb44e183a102b60e247df844705623202266c60309991aa631486a88de3033c306817d0ebe067c378475f8a0a18a417b8ed08eaf141417b86c68de30bf4365c2d51fa1033e0be8af7019e1254250849b0d962934373c8ad1a0a2902365c60d02fa2bdc06784a10936123437386cb033e22843eb863309f610b467b8cd908a6042444f8323065a0e244d8892b11551b2e0cf8fba819f05f457b80cf033e087e45682d305fa2842067c19f043e18340be8af705fa18a429b8505019e10b427d86330eae1b2c78286f1141d1d5e31485370a0a033c21684fb0c661b2c78282d311561bc6252865308aa062470b40cf85fa141431c80d1019e281a068c63905560b4c45180d1113d087e306817d15ee0bf40cf86f1140a087c2278a028de30b4c450821f089e227a365c7a9057f334c6a8428f946e289c068c42b057d033e215817705b621346d4815b0f961f34493879f0eae06c40688469051e1b2c06746a98cc20eba306c2fd02fa2bdc30686a902f620ca354c17b0d520bf450446a982f619ce169819f114918360be8af7001218342678a7d1f9e29146d48fc110a118360be8af70106183417e880105ee3e2c57d460d94722164522408382d6348404182ee8b43125424d89d082fb2bdc004807b0b42183417e8633085a13ec31485050ce61aa40ad86f103a20bdc3ce87bb0ec605f426646f18a0a28044da86450d0a1f2c3ae8e3f071233644e746a98c520bbc70b821b0c6e194c34287c70f960bdc3c48a0113fe1a5e2eb8e268ce718cc216850514da284c322869702b61a143e5875d1c7e0e24339469794da0bbc70b821b0ca630c46be467399b228d2306c2fd0b4201ec27d800915ee18a4306815b0d2e19cc59c8a9d13ce14dc144864503a20bdc3ce883f16e91a5e4268a4e8c1b141431482ef04363f5c3e587cd0f121e3430682f7140226d44f385370856091a306ca6d0a6e16ac1c4860c8ce713142158ae48c1b0aac51a417d8bfe05f22d0c07b00122bdc2d0817b14b2183422e82cf1ec105ee0b58d21124e0bbc345817a8b4301ec0048af7099e27c45a48b2714b2074417b85a10c1b0bf455245a18a6e13ec31488f90f39133e2178dee888f39fc1c487730eb6133a1c7c4a519ed0d660eb81e5004d0c9e32a82090a920d642c840838d16084203dc009010201ec5a789fd162e2d5c31580830c460a1c307862105260a7c14c8a6715620bdc322878d0f960c9c5a284251c1a37f475d4327956219145ab816b09e2390c273850110e21a045aa85d5039725847bb892881070204004807b162e18ac5ab89fd169e020c5a284250396299c17b879d1c1a3aec2d0824705fa2ac20e5c50501fa0bf44878b4b1561020e03d800901022d3c58b862b13fa05ac69182fd05de34844938a6715621a2c0bd82f70c8a1f9c59a407b801201ec4fb881b14c20bdc5a985370c52020c7ec879d048e0bf45564083801227dc0e8862905fa1f54556407b903600244c2862900f6268c50085370106188c3078299136a072c4f88425048e1d7c223838912c2273a0e5c0091bde390c28888050ce5020e004808313e2109428281ca848f0a24322879283970bf44da82890c8a072674a8d46810700240b582ef1a42249c345808302f705ac17781c9076214440d181ca810721644f3407b930a206c04182990c1e0a1c31180090c5205ec17b81d10f1a19d43e58707056603bc123807b16922adc129c5051a8d01ee0e8862905ee1e8c3bc86750e0e0acc22181770a6e1d345ba86450c822a9403d8e0d0b463aea123c1d10c52067c3ea88c282f700243148a6d142614dc322817b14b2109428287930ebe132c1c48961146905ee0048a6d0a6e05ac27884e7070e258451a8325048e2112041c98510360024314817b010629b45a482f70a0a))) (q (q (ReplayFast.packedGroup 6 0x268a404c6230571201609982cc8563188c31082b0900317542dd47ed8c5a307a399c27d0bd509ce2a085c904e616fc0dd87328faf0bcc5db44cf89e210f40b484cf0fab08bc27344cf89e2133c271839d02d2342a3c7cad50a0e2b323b8c42f099d1d8616680df0c491d7e512821d14d91d5e32b8ce08eab3afc2b147338b7e178411a472f81ee009a381c295052e009a354c29b0d511b2e21a84ce8d530a7401346878bd617d2339c507164d183627d8ccf004e03e422a46058d0e3a145a3850516a113de0448ec689bf18b442744d19d1a23f428488f281af035c06c8624819f18e406744cf89e21382265c43d09c5111e27b867e88870bdc47043af875e124424f888c875f274424c888a857f04c424342b186423ea2150c6550b190a661ac82b684ab0bdc0e8874c833b069c004417d90aa1e9207ec643033a1a02067c6430c8a2a72058c6430a1210ac73c8680810702b428d408189f6115203dc90509322ca200fcf0d19b500260418081003e00245a780b10106020400f8009169e01ec52d82d105fa2a9a058c2930532304c52d407b8106007c0408009169e0bf407e8aa705a6241200fc0810106007c0678a6500f600245ab80b1166634147b140b18102020c00f89fb019e299417b807b01622d0c0048b570c4e3da2067cfc500f502c627d80810012020c00f8b57085e05ac26884e707e6033c0858a650542133a03dc0810106007c42580810012020c00f8b57162a02c404080090106007c5ab8d2300f502c65a18aaf00f70b44532401f8106020400f807b05320a4c0be401f85fa095404080b100f6020c00f8d0502f5007e12a80810162133c03d80830c4e0afc1478f690562067c00f42b1935e0bdc506428f963e2a5a12acfc30161087e24a825481630bf403d8083010202c40bec19f02f7007c40e8a0c803f0b4400f40b182fa05ec058417d85fa020c040828f00f6087c0be8d1f0a2a00240cf82b0857f2a841688a528563189c26189ef192e0ac415f82d1135e2a5c17b8f68857f2924506811f11510ac64f58a5282fb0a3c058c081010601ec07e817d01620b4c55788ea851f0204041807b043e37bc17e84211a460a3c15882f713ae278c6df89b285631b1c1688507152d0a3e51e88591491095625088f4843f1cd40e4c49515fd05f65458aaf154102c655082d311fd01ee0408083001227f40588a6705ee18b403d81c90c460a640be808301020024558807b1bde34140e5c2cf121d07260418009010227f40588a6705ee18b403d84cf02fb2d147df80d185562bd2058c29302f9020e004808305260a6406880b11822297a058c0b1043e072c27d80d101060a6414386230e5e207a058c21f039603440418293133602c406880830526072410fc00901a2020c1498a610c46072c27d89f7050e1cba0e5c21f039601ec3548083043e01ec0688299103d087e0e5807b01a2020c149860d1475072e03d80d101060a6414381cb103e14dc31481d105ee0b441d787bb0f461e943ce8a890cba1d3c3bc86931a62110c39941cb80f614dc068808305320a4c30782870c52282c51d863f039629442128ecd064a258451641cb80f60344041829303930a64505863f0a6e0a7c310860f0c4605ac2788e4309ce14041c38efd0baa072c5e640d1810603440e4821f04aa0a8414c828e854313ec14c862302d6390c27383f3019e03fc7ce4255843e034404182990c52002455b8a0105ee191412a83b516910956068800914020bdc0e881c909f6020c14c86230c5205ac6f78e4309ce144406780e718a1087e0e480d101060a4c0048a6d052613ec311821f01fe3b120e4c083053201ec06881c904aa0a3e41a82d10eae2a8a12ac08301a201ec0e486231c86140414c82b11069072604180d100f6067c149821e81a3020c14c82870c46111c06881c904aa1f5468286ca84ab0724223808305320954250849b05a2067c45a425583920954223808305320a3c3af88328393034404182a1053e185c31184cb03920afa265c44701060a4c26f82bf833e09540418293088e0a6415f85051f990956068844701060a64143862302d613c41d884e70a22181406780e70996341427886cb03a20bdc15987030ef239fc19182548997188c1d8851102d613c427380cf021234141c385010a6e0a4c14f8c371716175433982d30fae132a339c299052620243aa8a0e8c0b05ac27880830c46139c1c380d10762140422382990542185c15f848d0942126c0cf8131090e2e2c6bb44df8942126c0cf88a0857f148c15f8766839313ec2468f2708aa114c084882281a3034404186231bde111c14c81c9051f067c36541c98eae20ca068c0830526188c6f781c90532111c29b8629051e0aac0cf80d1140e280c1c48cc0851f19cc50441c98106188c6f7844705320a4c30782871f823f1c26f89611f8e07245028a0307121e3a0e4c5370c520a3c21281c889bf14dc3148a39148a108c30289610e9e3ed2223c77109be111c03d84fb0a6e020c14c82870c4600243ea89b5100a27c4282864519b2273c1c48b8b1dfa1d844ff47d589f61cba3b8c0830526002426f8a590532284c414844700f613ec29b85050c8a336451a8389171629ac77e87618baa0e3c3aac2a1053e188430b8109004e1d261b0858a89bf111c03d84fb01060a4c14f82870c460024268816b09ce) (ReplayFast.packedGroup 6 0x108c24884489d7f0cec7c34ebb8b922e523a0c741101d3ade17c8ce89d6717045ca4ea38c2e18842c54ea18412085a74cc6451d35355e2e88d569d2b2fac2ab8bf29d1b146427584e682c71e640b188069cf310d42744e6b8b9e1582612c0f5025612a40ac43478ba20d1c6124e5d9cba290a303c89b116a03c443644d58c16181c1af84d49ccf36140924e5d864a28d272cc2ad0a6a0abc7b64e538a6a3a8a4c1c98301e22c42727c2f70f49390e2878e769c7f2c3425088ec9c7322bc0e8890e9c47126c24f89069c4325c407789429c3b04c4010820c9c1f19ec2fb4205840a085a706c49f11e937be20e85f69bd7244c0778a6a9baf17944f54dd58bca17c26e0c4a509090b9e145821d05cd366e3198d9a863b0c7426c83a29b7f39ac6014dad83c617442b14d7d818e06ba6bdc4f90682114a4edc9db004d35e625a83489aef267c510821d14d135b605d8c329acb10b432b812d090d356e319866f09da19fa6aac5051e712f6e33e8260818313ec5ed4035806a0302368c42d0da1354e75c84f30946353e02284529a670a341704d2d88563aca694c045021d348e315862d1141213e2a3884e9a07173c2b44cff89f6116267ec5dd1b81339613b89ea99c32cdc4898493163525f6329846912fa009a66fc3e50315336e1048210998313e422d4cbb8042043a65cc3f31e3109fe122826704fd32c625a8f5299570fa47cd4ca780ee2262151c02500460a8a640c2d110d50a8e151831498a3168c03c4c3384ce0a0a615c8a70a0e228a08ac03702292e5e1f8831706c92cce14880430571273600680110f5d272e2e485f09393170c59949c78b9a097a4e1c395172d12ee069813483a7138c27383f31c0d03f625d89cf01fa264c0e98eec8fdf140c29141d38976273c07e89930fde01a410b89c31392165c0e989ca938701a42e485f10bee085c13d840d1a9d1b6602386d903e1269609581588f870f541ff4755808e07c20e9c20903a512ee07e89930cce33e432889a50eaa270425d82cf11111d5667c8755097a271a3aac6670c9e270c07e89930ca2269467c85071a66130444440fd8eaa273c3e189a50cce33e4326864f091a272c4e1866b098212dc4e388891382141c08f842301fa17542eb89cd0b8217c23aacc2b1396165c4e481e70b921d52615c7c3185530c6381802701e60ae2615c9a50fde30ac2f185e5016a06a416988889857298c2fa840d016a09e4609c58f06de085a5e6c4f30832386a4fdc419130301a44fd497f8a0213823e1c7c303b6273a3e1c2910f86272c2cb8d6513911f0e14887ef0caa08241668d65064e0adc0f287c306b125f62a483610b21255e3148b5d0bf63db2492c1050972115a0dec1bd1122126c445478993ba27dc24e8898837b128424f89d482af30ac0ab81bd130633e410c80c71aa506f63c4897f1856055c2e685c90b8224944be89810b2e175c0de87cb18611e2661581571a6e260c108820704120c0c4a68b87179906f63ba87891d6a389c0e8821d12762e1c4ab415782ae304c49d8d3713060b444a68655041217342e48217007233f40f881bd0599055e609893b039a25fc2e4897d1866260c0ed8cf9129a0b3c43c8157186f085c13c8f429827304c4c18d370b82199c67c86170572055468881af0e66298a609c1df124a079c4be81cd1e4a18e4619897f0b82260461b85f513ae17542f18c29016a08740d4895710f20bf46094c37881a032c05a81af04f2356a619c59710c61dcc6698c318b823e4c4c04c2b8be2307e13e8c1098370bcc4fc4c1385a62532608cf250bee27ac2f84bdb999e114a5ecc5d51acd2f36168893a976b0e642704bad90ce17dc2f8856307de39625b0cb650421021e681808696b718a46ea423184d23d6a113c231044e00225aac0bf07fd2d2e0248d7a86570e9c1954b4785822e42355c0c900a21aaa5a1c3dd061a0d325a0c19b17592cfe2e38e5c966715042dd47d38b8615043e94b2d89da3d32593c6a100b92c7e1c385b8962b13ec7104b0786763cba566c4b915992bee145869295ef13b42704ae58b9a17c256fc08d04c52b6e2e38e0e959b0cec5514aaf9e0e0c0a410c26b1041204e1608812909f1704427425189f209423fac5c50fe921c6275887082d313c40b449858ba22612551c4ed1c9d29f63168f16829b034c0a643cb809636b21e4c3cb0cfa0f224ffc4470011212629088490d0927ee1af84b1070527e6314878c93eb03b471a49ef8ac23e3c77349eb819637aa4f2c2f50f191b3e21280ed08921b3c40749e380d204b4258815893b71aa43ab49d78bca17d24e8c6150c2e0392060c0c1011d0cd62a183350ac126c627889b08b0b161431249b3884a112a4d8cdaf016926be217843302e926162a281dd0ac525e602281148ce727e43398b4092bb1514426492b886e0c82494c12b01c923e632b8ade8f7f141c3df48e189422b6a438c50b02fd21567d989f68f9f0e243e7438b96c20e2c5ad44478ce2111a427c5dd0b7521362e4856290973c6c2fa48358cde20d2422c845196230cc1248caa908b2114120824f1855211660d8245194d20d6354883289973a5c5da84e482d305a42654833886a3c02418cd27073920a60238560871735e41c5824516bd208e0dd823a828b2f640a2813d17b5207e06d8130903b0c44013481b85ee0bc44dd475f8ebe)) (q (ReplayFast.packedGroup 6 0x2fba138c00b04e22fe4028840184fa27aa138c00b17fe031c0288baf17ea0fe405a827d00172ffc5f68c010ae209c42008bfb17e219842cd87811b321c640fb88210016167c34f440197fe0de41b88bf91b8e2fd2195c279018e01441078beb17fe100405a8bf5084e0fbc5fc832b175e2e92213c0511802371c2b78bf91b9e0de41f48bfd17f62fdc330845f1686109c2cd440180a2031c13c80b507d62fe41fb8bfd07a62fc405f8e150cc2147c20087430f061674107836b1d2939b61b68bf89c2b0dc45fd4b938ae615c45fa8b931801208605f8bf9013202dc028826d03f62fbc1608be71cde2e0c1f58c0110422fd2700c2c517cd36e63a28e010a310efe0988be68367066c0cc8be717d236e40d98bca80c709e45b68b6b0042038403186250eae194c1064063819a008408d845d04f20154309857f041a0af403181250d7e1aec39486a1077e2fd46268bbb1e3616c45a18bf6877f0fe405a8067016e0efa031cbe7028604fc5fd8bcb0e3a031c031848a824f364435b8e15057a0b145f3813f024d38565c68b6517ea37ee2b583529b070f6c5fc4ce58b6a2e7e746851a8f371a9c5f6476f8b3e08f2117c05302760af41e9814f17961e6c1178bf507ca1dbc70a8c00845f014c096814f0f362f2c04d83d302760af41178b9717562fdc5f983e10dc202d4600869d04f609dc6cc8bed17222fba117c053025a053c1178bf91796026c09d82bd173e30041f08d8317ed2e7e2b58ce50b0e2fbc5f68b9f1e2508be04d80a3045d360e15e813b025a360c5fe83d30a5e14626c1c09b014a0f9c1f18c0117ea2e5c1b7856b0b0e0d9c5e58bed17e61b846c181fa9beb09a45f847b787de14ac28c479b825a026c0518e75045f0f5c1ea83d907b62fc45fa8bf717fa30041178b968edf026c05283d307ca300405a827717de06dc5cf81f4862b0c54736405b80aa2db45b5805b00ba2fac01481b9005e009c18a8bf28e3b0144063837717e60dc41bc8bf517f20c1c1eb8bff1b8e0fec05a826504ee09ec5f787b717d91aae2b98bfe8367013c5f880bf005a017c34e8d911b321c745f6826903661aac0fa8c01057a0fec1fa8bfd17ee1dbc5a1819b033211745f38df517d11c765f880bf005a017c34e8d910e3a15ac37c8c0107f60fd45fe8bf71686119c22f8be717f605441628e1c8e3b37145fb83f50de63002195c30707ae371c2ab8bf1017e1e6c2b98bed04f637ec1fa8bf70f861c741954dfb818e014405a4be3817a017a3cdc79b069d2ebe063805117c60c345fb8dc7175e0fd46fd85731c2b2fb413d80b49bf7031c02883d706a6117c5dd8bfc9b8f30041828bf097c72f8c600856f1bf61c9c655c7851b8d2f8e06383d7175e0d3c1a6857308c6117c5f68be717fa09ec1fd8d00975f031c02887271b022ebc6e8874307ae0fec5fe851f17e22ef605f8400975f02d4132827704f62fbc5f681b70ae607da5d2cbfb06ee2fca3cdc4270b311cb6186879b0e5a37446fd4b5587e60c72493c06f17c520865ff857707ca0de45fd86610b361e046c88d99069e1c5e0088f1c8d5702fc1388cde87730ee4655431789ba34620d8c0970ae209b437187170d3e168c18b8bf6801715c413481b10016004400281b717de09d411b823d047e0bb41408be90dee37445d38dfb00be2fd45e586ab17fa0f9c0cc88128d57015c1fb80c71cdd1a7e1348bbd07b60f9c5fc8bfd104200140db8bef04ea1aac34f8bca904315c41348ba503ed20562b88269102601bc036800b17de2fa45d781f705da09d411f86e304721c5c2cf85da902709a402687af0d6635cc0d881b70f2a08fc5f785db1a921c6c2cf82e9124d0c5e05181f307fa39d41f880570ae209a47378bef04da1b8c6cc87170d3a176c2cf8f7707722fcc6e4836f179507ce2b880a304d22fe41828bf500ae0fc418b81f31cde2fbc13686e30e8a1c5c5aa85db074a167c1ce41f383e6031c10b46fb97f215ac13483c11c2a0f5c1ed83d917ea30041178bfc878300040058edc845f15ac1fb80570b0e2fb413483c11b9e02d45fc80c717961bec1178bf68df701c41ea8e14845f0d7c06383f71d1608bc1c2440390262f9a1e0c58717da09a42b582770bd22fbc03781b704da1ebc371874507ee0d7c28c851d0a5e2fe41ea840317ee0e947bb43bf9b0e2f2a117c30f16da2dac1df83c1045e16b433f43c1877e2db45b583c10cfd1bce5ff8305904215bc13580bf07ae1bdc37986fb1ba21c643a28dfb06a620545aa8401060a0c34283859f074a2fdc1178bfc8df32fc413580bf17fe1be4702c7270d4638146fd469f8d3e017a781c3d707ca2fe46008bbb082e3c42780c3db017a344c6c34b1588aa2c5408c4efd8bee032410c4dc1856e353402181108c0b1a0c31c860498d310b46e04c61893e12845854c5398a631841208c6888e711cc23c81c28f133d0c10c41bd837a1e2277ac8bf11853bb623f862498ff31fc776891f01de245a776c0eb01da265263fc88b10d203c44414c779cf631da3dac7b518fe0eac5fc47b5875a0e9c5fb41c5817a1ed43e14025804a07144268348822f011408b47c3874e1f0a030c6bb0d4201824b6c87d12da03bc49f4ee18c4216cc7a34ed581c205ba766c5c10bc217c265cc8371e7d0efe1df84d319713b2e0348ea09a070ce46814ec785ee01dc07881869d8b) (q (ReplayFast.packedGroup 6 0x30040268bf701962fc40c581f317fd062e00d800f016a39d40af8c0117e20f6c05b809917da036c5f4806d1026057c600809917da03762b88bfe809b057c60083e10036003c05a80b701322fb402680db17d201b406e805f019a062c5fa81b7025e34741818bfd05b606646c78806836f062c5fa815f18020f841c3801b001e02d405b809917da036c5f480df00be033401183650ad60b7c5cf8bfc8317057c600809917da15dc183415f8036003c05a80b701322fb402680db17d201b406f80dd00be008c5b68b6b0612167c1a78bf7071a062c20f86250b663b845f782bd025e06dc5c886db1bbe37643958dd30446057c16e418b801e2dac5b680db01ba037c184834f17ee006c05a80b717d2017c06682c903160c0c16d8bf105061bd46cb880717fa11f4672438d96d62db406d80dd01be0c241a78bf70ad615f41838bf4869f16c42da818b0c490c2600d800f016a02dc04c8bed01be037406d805f00462db45b587330ad615f45fa830717ee1bcc1d1839d1e66134c1d28417155e2fe415e83d707fe1f240fd43078036003c05a80b701322fb402f83dd0016136c5e542df809a01b40cc87a7014e0af4364830305b6201a16ec59f0a8e0e3422f830d17e9062e1648f46801f02645f680bb001e2fbc1e9804d01b62fa4036805f03162fd41fb83f107f22ff45fb8c010332131c6d085a30d6a1a743988308831702645f680bb001e2fbc0db83d3009a036c5f4806d00be03345b4818b18020fec1fa8bfd17ee06640538dd30f5e1b246e885750af2201c5a182dd05be11920c5c1b707a6036c5f4805f1e3a15dc37189270e5206641a78bfd061a0fcc5fb40bb80162f2c05d8bf0801f0f4c04c8bed01b62fa402f800f03322ff41fd83f7001630045fa818b1795003e1e9809917da013406d8be900da017c05386b31ba61ad43648d811ba21cc41838c01001e0fc45fa85770e2e0d3e1e9834e801f036c5f4806d00be0f4c04c8bed009a029c36486b50e620c1c6008dd31ba203340108bf70e4208f416d8807001d1c865fb8c0107a601b402f804d0d6a1cc46e98ba71ba2167c18484c7001f2ff41fb8bf50aee003a184c3d3071a0c341848bf517e60dac1b48bcb0df338546c3430787a6033401083f907f60fd45fa8bfd17ee131c403830d060d1bce1d1839d09de138a20fcb6d16d6107c5fe83e307be2fd45fb845f1d123bb220fcb6d16d61bcc5fa83d717f2107c1ee8bf6883f105c20f8f110c4a11f428c46f388f6117a2d6c01b016e02f405a83ef17f107f65df81fc89b3037406d83e707ca0f845fe8bf517ee34745cb4099858a037c06e802116da2dac106809917ea09962c085890c4902665b58b6d01be0374010820d0afe30042b580db17d2017c04c800b17961364132819917fa0fb437c8bf889b30f940668021017a2fe41f483ed17ee2ff45ff830d098e0d3c396872117de365c3958807060f0e3416d876e84cb2dac5b6857f00162f2c60083e50ad601b439141639b56376a04ccb6b16da037c06e8021041a15fc600801b016a02645e5827101922fe204ccb6b16da037c06e8021041a15fc600801b016a1be473a405f80422db45b582651bea343c6008dc7041a017c5f380dd01be15fa02fc2650036058c6878c01004237d46e3820d0bce02d47468bf50142033402f8067179604fc79e8099024504a65a0812901332ff422e84630a3214b45fd405f84ca058c6878c01004237d46e3820d0bce15ac7468bf5014a026401180150d7e1aec39486a1069e1bcc1a98007061a0c1c5fe845d08c6017c5fb8bf30a3614645fd8bcb0b5a136426e89c31af2083c2c94dc7857a37d40508099019a0b145f38b93027e371a3abc023004205842c385b1053a1d5a746cdf51d2a0a741628e8d17ce008c2c3845f0872018c07247578eae117a74acdf500420584746416382c63a366008d0f84d62fc22c2cbfd100e2fda195cd0f0251058e6fa8265019a00840b183f907f60fd45fa8bfd17ee0cac10682bd0b0a2f9c2338b411a1f343c5a14585804237d4132832b058a0832195c16307f22fd41fa8bf7061a0fec5fe8df5014a0334011801500362db45b5856b069e1c846cb832b05b63ea4403857f01c62fa2195c1630ad60fd45fb83fb17fa0fe45fa8df504ca03341818e11057a20645f3416384ca00840b1823d0655058e132801b1bea008c00a8b6d16d63ea40b185eb0aff15fc2c2416380460b6c6fa8265019a037c21e80e308722f9c1d18be917ee17ac2b5858717ea058c28d8bfc9beb37d45f64ce599ca10f428d4e8987ea16c47444e1582922fea6e3c7810241340603782411ae51b863708bf2817b02f45c94baf8d56136a0e3c1c704792e9605d8b9380162f2a410cddb18011e0635d86a11b0d1c9609f8bca8e3b04fc5f3471987ca0f6c7368bf48de7119c1a9469f86ce2fca0d8c057016a39bc13c8bef17da2fc403781b7172602ec0d88f1e8b37161c22fc3f906c90cae5f7826717e109c63798bf080a315bc5ff400f861a0d3a005c32b04e22fec005837117e9002e1388bfb0e3a2ff41bb8bf300162fb45ff80c700a215cc18383e3069e1c9c6e88d810e8609b45f78277001e2f9c68089eb07ea2fe45fb8bf1017e1f0a007cbed17fe15cc1388bfb06ee2fcc183871d17fa0f8c1a787271b021c9435d82c103f2003c5a044279cde) (ReplayFast.packedGroup 6 0x2fda00dc01b0d421c2c02c80ab02921e2415e82d8803702dc00d4097800211742318be7058a04e2031c269174a00045d38ddf1b0e048409d8141057a04c2030c3fd174a1bea028cbef1d0e2fa200dc1491b0d00362018bca8003008c0008bf500c22fa400683d307c60f741eb8bfd17ee2fe426e839b08223d12006c00117ea0034007cbed17e2002c5e586ab0461003613c800d17fa01845f480e3001e2f9c00d805118020fec05a8063035a1462028c09700a1026609f8d86812f00041388bf480bf0fec7454051801a2ff400d8dcf17f1003605d806117d2003415e802101322fb413c820d16d62db407180e10afe378c5f7806f180215ac0078be7033600045fa804b00be006c35a82710e522fe43cc8f8d17ed003604c8bed04f2003c5f3819b00022fd4233806117d2038c070805f019a00845b68b6b16821afc39480511bba01bc038800d17de2fdc1aa82ed0ad61ba410685b7058e1892028c00117ea16b46008051012d02665f88b93174a003c5f3805f03361a9a041cde1139a0d52030c00117ea003c5f3804b00be01b40cb8bf101b62e942b580610d362ff2030c01b01b60184007815b13a200045fa808307ba2fdc781859081072fc4053801b174a026c05a800f17ce065c036815b0096017c0668023002a1ab46cb8099057a0c0c16d8fa902ca03942628082813302645f8409b813630040078be7032e01b40008bf50096017c1e983f507f61ad45fb8bfd0e520c34233834c81b7003c5f3806117da0b04053800117ea006c06d83d307ae39d405a40db97e22e9404d8c01001e2f9c0cb806d00022fd402f80cd0036377422e846708c62ff45fd8bbb1e361edc79840a781b6026e0308bed001e2f9c0cb800117ea017c2bb83e5024600045fa806117da15dc0078be701360b0404b409b801e2f9c0308bed058200045fa83e5001e2f9c0cb805f00da012c35a87290d6636040308bed0aee07f204bc00117ea003c5f380cd003602dc05e80b517f20fb41f48bfd10322fda030c0bb04f2025c600806d001e2f9c0cb805f0096056c030809b014e1aec0008bf5019a008410682bd053a09c46ee8b4101ca2fe422e846317fa10f45fd83ed0a56144a04bc06d001e2f9c0cb805f0096056c030809b014e1aec0008bf5019a008413d820d057a025a04dc00117ea003c00d802107a60f941f18c0117fa09ec10680b5053a039421e80838872020a04cc00f17ce065c036805f1b6e2e4a030c15b001e0004030809917f209e400d89ea81332fc40ad82790132003c5f3819700da00045fa804b00be0f5c34640998002003c2d68060812f2d045fe83fb025101864e88ea30b16187c0724001801e2f9c025806116d62db4000809b17da04945f4819700be01b40af86b30f2a1ab46cb85871802081c2c485810ad6025c15e80cd0046005400d802106060b6c7d48cef04ca10f40b285db0132167c68c851b0b09057e000809b17da081c00d80b7017a02d41f58bf8824b03840718264824709d45f88bef174a249a04dc00f17ce0b0404b406180c22f2c1e9801b00ce02d413e8c0106de360a030c00f17ce04fc030809b1b0d01861e98097001e2f9c0308bf907aa2fdc0af819880c30f4c06680a3001e2f9c34e86b7024611741b68bfb08c22ff45f8806108361462030c6a31b561a746cc809b07a600040308bed0b0e2082030c0010ad6006c13684268003003c5f380cd004606941b2845d00022fe41b6836f1796050403080a30136048c6c2812480c3008c0d2800117f20dbc5e5836717e600bc1b6800f02820d9422e8be7019a06c45fe819b00c2048a0d8c1a500022fe41b78bcb17fe006c73a8bbb03623002000c023034a0d9421c8097057a003c5f3805f16da2dac0008bfd08da11e40058bcb028206dc0cb8be901c22fc43128de30a662fbc5e58bfb017a0ff45b48bff070a361c19186a31b561e14140824304821e743bb86610aba16720dbc023034a0d940008bfd08da003c0058bcb028202f422e8be7019a1e040914001817a003c5f3819b07b22e4c01181a506ca11740078be700be03340db8123000236c20dbc00f0e39069604b82bd001e2f9c01080b3041a06661608bec812f003c5f3804b00be033404b83d307ee0fc41f58bfd17ee2fe40cd8071017a1ad46ee874508c22fec1b487c317e5025e00780970d761a840058bcb17e2062c0a083691b922fca0c5cba51b0d04961b683670249057e007802116da2dac1ed83d918022ff40b08757053a0c5c18e80e4824b050437041219b8600140fa4097801e2f9c0118b6d16d6048404b80a30336065c5fe8be9001603840718bcb02be2fb40928365031615f473a804d809a3002092c00f17ce033422e846d028204920c5c05f00460d942b581fb1b721b8a0afc09704f2057a090c00f17ce0334090800b0e49000635d8001164d057e00d80b5001e2f9c066802316da2dac0cd819717fa2fa400581a501c22f2c132836508ba11b40a08e671b0d02661fb83f117fa131c5fb400f801e026406dc27d180102665f8800f013209e45f6409981320f6c38c83e509b22fe45fd8bf50ad60d9c1b78bf317962ffc6e48cab0d45026604c8ba5102a2ffa04cc00f016602ac06d8be900be006c04b80a303322ff45dd800b04f230045e58bed009a337c5fa404d83622ffa007c01b01322fb400780b502be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e591850716790186030890b11de123c47d406180c2274c47440618936217202fc06b04ce09146b9400d80aa003202dc28b05f20744173821d0fe205e4159405785f63e9a029c2fb0f21014619b8cc0809f0cec22b861f1e5d013630986151871012610e828d05e60b82017c4911efd00b60ad8c9a80530c8c0e68e7e80370bcc50e40118b8e08b42df400f81aa2182005c5d309ed001e2e881e30b2500160a2814302922f52001c003196609246564003849e0914654400180062fc41338bef04d630041348bed014a02840038be700162f2c0008bf5000a1a74093845d012e119c5fd805f17f90016002800b1796001c5f380b701310006001826717de09ac600826917da0294050800717ce001405b80ad00162f2c0008b6d16d6161c5c682c3058e325409f845d00b6049c34e4003800e2f9c00280b700162f2c00180a31cea1e6c0078bf500162f2c1ec83db17fa30042c3801a801f00141eb8e748007001c5f3800b179604fc0028003009a1a8c6d5800717ce065c5f48bf100162f2c000800f1ada2fba007c1a31d0d000e0088bed009e2fc40038be7000a02dc0058bcb009235c40148003005e00b41e58bf317d60af4007404f80022db45b5806f00e201b45f78bf717d207041768d490dd205d42e384d70cfd00460058bcb000e2f9c09f804d0d3a366435b800717ce001400081a3168e2e3c028400f8372001405580a900162f2c000820d0ad6009c40e830f17ee1e845fa400d83720c52003c00d000e2fd423d8bfd08e22fec0058bcb17e2003c5f680630e8600445fc83d90a3e2ef2008c0cb0009001e5f8800f17da09a4006845d000e1a746c88d990d5607dc0088350800f002c5e58005016e000400387b90261001e0058bcb17e2003c5f6800d08ba001405b82bd000e2ff423786f8800f09a40058bcb000a0f8c73a8be30242001c6c586e2801f000400782c50261003e0068005016e02ac054800b179600045b68b6b025a003c5fa847108ee11fc23d8bfb03862ff4106816106c2300401383e7005202f473a400f8276001405b800b17962f1c6c8800d025a11740078bfd00160014055804f0ad61e22027c3e31b220d4a007c00d08ba00140558b6d16d611d423e81c31cea08341eb8dfa801b000409981a9000b002c5e58001001a2fd40298bf900c200141fb83f917fa30040cd8be7001e013c0418bfb0a3e3c02027c061001a2fd400283f717fa066c03f8be6801f01840068bf5000a0fdc5fe819b17ce002c5e5800102760524099847117f50016030800d17ea015c0278bed17e2002c5e58e6f17de001404d871e800b00345fa804f17da00145f380571cde2fbc026869d1b322d1a002c00f00a62fe40068bf517e2013c5f6826900162f2c000813902660af409d804d0d3a36640fa81fb000a15ac5cb8bab17ee07145f9404d80162f2c0c58bf0801f0184007800d17ea015c0058bcb00fe2f9c0cd8bfd1776013203fc05317f2003c0068bf5009e2fb45f8800b179611c423d8bfb17fa147c0318743177901860538bef001e00345fa805717e2013c5f6826900162f2c5d2804900c2374c0388bf707e202d413b8c0100fe15ac1e0407f809e2fb406e807e814f003c5f8804f17da09a40058bcb174a01240378dd300c3002c5e58bf1009e2fb40298bf9174e01845f9800d17ea0da40314061805e2f8a029c053001a2fd402b83eb00bb09f405a4053980200345fa8bf1009e2fb40058bcb174a0db403186f71bb5003e0068bf500ae2fc40278bed00162f2c5d283d3001e014c0a08e6f17de01845fc80a718020d9c5f9802f00ba1a745ff8d990ae209b2030c06117fa00345fa805707b62eec60040a780c22ff40068bf500ae2eea030c00d17ea015c1ec83e707be2fe46008bf704fa36ca029c00d17ea014c5fe83d91cd9014e0068bf508da39b40058bcb014600345fa8bf1009e2fb41ea8bf700c22e5a007c00d17ea015c0058bcb17e2013c5f68001001e04c409982bd08f62ff41ec83e707be2fe46008bf71b6609dc5f78b911b321a746e4869e801f00345fa8001045e04e423d8bfd07b20f9c5fc8b8318010036000800f01460034029845d026608bc09c400f809e003a04dc2bd000204ec08e83be810705440994053801a014c04183dd01362fda041cbf1009e2fb41348ba50d56020a04dc09b17f236cc5f8804f17da09a40058bcb174a337c6008bff04ee15cc5f7826d0dc63664394869d06a2001c6e1400d97e2013c5f6800b0019026e5f8804f17da09a40058bcb174a0f5c5d7404f84f2013c04d8bf4809f013c5fc80550d5d026e0278bf900aa2ffc5f88ba500162f2c05a83ef1802058c702404f80aa2fc40058bcb17fe02d4066809b17ea0c14600804f07f60fd41068bfd17ee0af40538e0108ce0cac5a18003017503365ff80cd06ba2fd2066c56b00162f2c5f88ba5060a30041fa85e717ee37143938dab1ada0a145f7823f0d1502f628f8d1317c502ee39486a517c5013e60083fb17fa013c05e83d3037207045f58bef04ce340405980a70365026e5f88ba507f20fc46008bf7013606e40e08beb0dae2fba04dc3f117ee0fdc5fe83f918022e94000820d014e026c5c940a78336380204dc04900e209ac1e983bb169639ec014830f1a15006e04d8bfb07ee015413c80b500362ffa04dc36908da2fcc5cb802f038a) (ReplayFast.packedGroup 6 0xa743b042dd8c4e303a164c015099d091e3168246850718b4604426989de3f5212dc5cb187908c60618e1283fb189c3168a5882e310b46828af702e107160218d4a808b043c0898045154506d620681838bc617d20afc4f50b9e10440da4153864a126c6df40ff89f603fc25c8e5682a3141c42440b78b9a366a02ac05514da057c508864504b617540a98a5f1a762934141850710a23d3a02ac25b0baa054c52f815114ca01545268f0f015f0ff45c4405580aa02bc4a0815114ca189c0c181c50c3e14fc309815f1422096c05b84b103f902de05b848107f21cca0e2c9a10b923cbc0db832314663824778418382a229940c1825a82bf0544532825b02be060e05283ef0389057e412815114ca057c2278a3303b629b431c80b70c4e096c2ea815314be18c40578231128201544d08edf00ee1eec3e586d31e9e35545268a5710663c440c18e7884b7054413441fb8b9237ba0a8c1fb050629340a98a5f1a7629b424d8a41094222b43148055016e1e3436887cb14220544071825314ad05460fd8283149a34ec536815314be126c5208cd9146618a402a878d0f5605443dd86d30f96268412d84ed14ae2e146aa41fb82a6297c0fd8a6d0c5201544fc8e710f560ff40a885f685032b9420080a483f707ec314805502a63de452f40af82a6297c05782810a0e2932140c0af0a0201540a98a5f050234ec536850514ae19bc21a84f109c60ec40ad8a2305b2299431c862713f20b243d287ab14d236d40a88bb70cfe135450842d98c623b220fdcd3b149902be0578a4d03f60a060a98a5f1a7629b424d84a10dcd07ee0578a4d03f60a02164c59716b907ee313805502a63b4452f40af850601540a98a5f0c8636a442487cb07fa27e45c48a6480ab02bc52b815303f6038c5208055149a216452f40af80aa2934141815314be1fbc02a8a4d02a6297c3b38cd31b5101560a981fb14be209469d8a6d00aa126c2508a41115a341416e80ae80ab34ec536815303f6173452f882505b2299416f8ae5014a113c1f7841d146602dc31c82c90a0a295c33780e30d9613c45208f77077219fc05a8055064a2f042f28ba3178615cc53442df815e054c0fd882505bb2b9405283ef1b490b6669d8a6d02a607ec2e68a5f104a18c457280a507de107431c82c90a0a295c337867f09e2381c05740b78a0218e405b40bb883a0e145d58382816f054c05b8a5f050602ec53685230c4e054c52f8769059207ec3c640bb8506054c52f82c919f207ec25b80bb14810a0e0a98a5f092a125c5368cd1115909a64e58a64816f054c52f8a4d050622b42598a6d05b2123424d8a41085a0b6c16e8479104a01a405b8c250432085c196826885bb0a0c4568a4d096629b416c848d02a6297c24d8a41085a0b6c68282310c6620940348c25043206fc0138357065a02da16dc103067a115a16cc283115a29340a98a5f096629b431382c903f63b42164cae5014a17541fe8f4a850729340a98a5f0506173457280a50baa0ff46f486811ab61f44520876d093a1482141c15314be07ec69d8a6d0c4e128476842819a7629b213bc62b1c6909c6299855884db0cb4229417d82ba05f2135c1e31a0509a60dc802684cf18ac4fa426586be194c2168480849718c479641fd85a622b20d8c1b103d9054e3358a6d083207f45ca867d0b92172c7ca81510a6229945198a410f56123425583250e1a054a0a8c5cd1342172c2e48a650cfa092c52f81fb1466189c3dd86d302a2096e246849b0942125452088ad149a33dc68280e70fee25020a8c6271da23c1428085050a0e29a452b8a4d06be194c21a817f09c2122c2408151103e026c1048f110b21092e2e689a10b9628cc2e48a650cfa07f420c87fb0a62290425f84ab115a293411781a71281090e17d879c84632504338866f0c12288c0ae8a5683fb10640fe85f684470d047be41fd8b9a14040fe89a1034e250417d86c7095a29b20fec52d149a07f428685cd1342172c51985c914ca06ac0d388ad128208bc5208aa31c32088c06a8d28845f0c9421180ed1dc9088e33e842f1c32139c03f8f3283fb146c1fd852f0be907ee4d082f305f6288c004894083ef17447cf41f581e206020f9c2fb00ee337412d41c58b9a078c4338f5d0d623e7a0e1c541036f0ce479741b389f2114a0d8ccf50a61069624380d3057d068614582f10565066e13c820c803f0e2400f85a4833314cc2fd8ec30b75062e316849d01de062c31680ef1a29062e3018e3482f312544f94165843a326a0b1c583177105861fd80a90e65057e310829d05363b9c79741499aa205163e5870f0eba133417141438c560b920a0cbe107522f7a094cc05191d049e4b6812701da03c4455412791da03ac51f412587a213bc1d183c88247036475541218b4e3a94170411d86ae195c2168633067a0dac3548b67184a2d340e1802681c717346ad40e185ea1d0206ec0c301b700f404640cd8cfa17da05ec5c51e6d02ee3158ed0816f12c412540a98cda3922053c9ef1f1e38a477387de814b17342fb40a38bc23332050cb331a35026e1af82090b1d02662a48748812f010c01c8158810700e40f8407f80460064087407180e2259c0758a3880e303b4077893880db3d04036849f09422bf202ac05504f60682037ce231c7d000e0018c35183a0904617406d9e822cbc7a0849d1609)) (q (ReplayFast.packedGroup 6 0x5d645488cd11fe241417883b4819318e42cb80c9022b165c16a80551aee30a2064c8cf1156225448088df12220a2c0e88690818b196c1ae86f9001a01041408301098619e42fb867d0b82172c2f58f1b07f20fec1fa8d1100760dec1c1808f0dba0d24189811509c23bda020c2810602010421680c50bee17042f583f907f634fa062c42d0cae17b41f780b501923bf410b86ad058a37a4634404185020c0433c85f70cfa17042e585eb1e360fe41fd83f51a2231342ed81750dea3f7c0ca80410189003637c800d0602100437183f909721142006c6f906ba0c0433c86e307f2113c0348d5d1c1e085c1bf821905860b1c36e800c8df319e42fa43f3965a0fcc06a46e3835202d20b7c6e309bd035621784ed02de0354273458b8bc60d8c2c546f592f204541bf46f39baa02d2374c4d105aa106a373c5c10bba17ba371c1ad0b0217d233cc3010d95189631986250cf21152370c33d0dc20e1201bc33d070a00dc22d46e1806e115a365c40d083a02d22bfce650f95043608685f483930724585410d9be2383c2bf40fb821a03ea1a1c4f9086215e418e834308b51aee6a784548d5719f42f8435d8d56082404d835d0bca1aec05a458f8b1e228424c8a368b1f124424f88a286bb178c1ae858e8d570a0466d8ea10072082432a832700d21aac36581f08daf0e1c12846d1885e1ab2365c02105362012364c201042d1afe0d680b48b4313ec31185a1067a38aa1ddc66d07750c6e18d838081f703ec01346bb80ce3a8235bc42b0a1205f235ac2d511d51ace24c849111d51ac6196831c8d5f23d416a8a488d5b18cc3378e1f17411aae1488d4d193a1aa216fc2df1009112610487f2869f108c078834f08911aa61ac8d1a8d4f19f422946a585260adc0f28d211cbe0354088414585ea094c282815d02891a8e2ee85f0894735a40d744158b9610520d8c42d09e606c21b2c4a306c906c675c84a303611a8617d89f88d3f142c1f5469d82b613c40bf469b840e0c0a2f4ccd31b6a351c2808bb702b62cb22f3c5e70bd202d2348c21d0a6e0bcc3148ea907121e2c41f8c2c8b5714dc38887130eee1bb43c3855d0ff20eac2d54521816e18cc27d85208d1b07440d0414182822f4c1d383ad17a11a065f2813f193119960e6886288773c9421d406d9e4a01b2237cf2508dd0eee79283ba838b3c940e2438b9e4a0e2a18ecf2506390e36792838c86cf3c941b344019e4a1002140cf2505010476792811c82473c9409140a39e4a028a307cf251b650c56792831480bb3c9402e460d9e4a38a2060cf2501811826792897c8bf73c946eb41d39e4a074a053cf25014d0ac679282b08bb73c944d845b79e4a20722d8cf25106916b67928e068b533c9430645a79e4a1c0a2d0cf250d511676792885686b33c941ac45939e4a3ea22c8cf251dcd16267928e6e8b0b3c946f645839e4a373a2c0cf25177502d679280b48afb3c9466b40279e4a009a2bccf25199d15d62118491130d15c631a80a8817b14cc05e45598ba6310a0a9c32502a617ec2fe8b590ab1153e3fe8c02882f1fe40b1cb711be501f679289c302da39141ca85c105da058c2de8bbb082e01f479d45499e4a10ec5da8026866312a470c42999e4a0a620d9c33103650a8679281070e5d082e10582a0828305045e7452f884609da295c5cb07fd05f617a817c8a4302a4004451f89da398a289c46718b9143604485d304c513de085880919fd137e2798e1a89bb13cc298423384660bba26dc5a9133a0bec49e443d8972041471e87ff0c46136c21e41c784ea071a21ec2db18620cb421e44db852a1ffa26cc4b70cc9135e27d845a89ab184c30a84b71871134e25c804e899f16844f0849113a913360ae84de88373f0420d8a50898f2d142828b4e897f01dc00044b3967a3cfc586447f843a014a23ecb291d8a2c2a23dc6290c562c5a23cc5cd172911de25a847589e6116a238c3251ddd01b647c89da80c301b4030446f863a115a0bcc63d02f111b617a8816887b333c492443b887a10ec0134129980a04a460383ad1925119606c8f5888c700441fa8ada88c329840d08ad4884f0bd41788942883f08b43e042eb85d63b5220dc509148d100e1d385a487ff18cc67143f78fd606421f8c2f112350fae21a848487cf0b4445043e5827a32621f1c00118ce091463743e185e61f1a1efc3df07c2230c24888b687c3124c24f8a9c87bf22d4542849915210f764da89a3059e22621edc62d1b290e362e8838d130a3b9a1e6c3cd173a0f1a00fc42b02ba007a1ecc3f51e310f5e034837c87ab10cc08743cb897201421e0c6291a0d0efe038893887771aa4013854f0fc90ea61af83088747039c4f1438d8ac238a40f78568829305740a443678d520d9a1c5c1d503c2009a1b3c6571afd01c603888e701e222921b2c42d03d90d861b08e2101da03ac521436191de220407888ae86ab334c7424353893e23821a8cbb716e6351a1a7cea70565071e30b860f0c3a188c0e3434d982a0d3449d416f82de139a1a6cc1505ea2872195ca9b00a90c7607a8103004d07d617c81f4862f190c7a7427f817209fa187c5c917590b2601082c885b712e416d40998ca60262186cd9307150c262548d64860f129472843058b9a098a0c8c4ed1c4903760c880dc85cf170c68642e58b8233f2171c42d1aa50b86065869085bf) (ReplayFast.packedGroup 6 0x41e15b82bb020e169a149c02f00120034103c3030bca081c60989d684ab2ae455f8acf1eae2b4a101c363143e0bcc4ce41f38b4e0a8415c41b5815606ba09ccf09116502fe1928ef8805f00bc00680bf03ae07940f981390cba15e40d780ab083a019c0da413982721a9425141f380d206a410b82070d96060e0c180b4836b0c0c10b8293021904e620c81ab13ae1a9418140fd8bfe157205fc211170e1a6a017c075005d025e17d82f5132101d62e481b503f61bca017c075005e02fc006892f05a603f443580690972025a05fc075005e015422786270d0604e417d80bf0f1a166209cc00d05a6220c03484b91db6025e10b820303e2005416d8097085a04e205fc6830cba189c17d87bb0e761e943b2879d0eee19d438a89f90f9614dc31f866105a61ba403b82551cfe014c10e81f3080639c405f8a1c84ab07342ab82548dd3012405f8a148d07003450686830d8319f4350cc1f0d551a0e32e8627001a263c17d87bb0e761e743bb86a10f96280c03b8a0b0d0639fc029832303e63e1c18b8a068d071984006898f0cba1a843b48a0b1406189c0e685570432084402b806504060e1c1c485230af225fc504407585a201d4017800d129e003448c82f712a6074431387a30ef239fc191800d0cba253448c82f7001a189c33082d510da01a425c83811ef20d7c4a5407585a200bc17c844f0c4e1e3403a85998f9618e4006859902f5197620c89d70bea06b4374407585f2189c3c687cb00ea003431c82d50b32221203ac2f90c4e1e343e58075001a18e416a88c10b3301a425c8edb042e02fc1018e11012e07c203ac1d105f2189c3d186750e0e1e946da86ed00b61eec39d878d0f96003432e807500ee014c0f98682844b12e455141f38baa168c5d94075817e29ba017c02f00ea24d44ca82fb00aa003450286270cea1e3438a87cb0092285c0068a050c7e02fe17f868301331b2c4c54075805e003442d802f001a34bc017844f001a209c168800d0c4e269c53b8a8f00a60874538866105f2003431382d5116a06ac04c8a891ef22a12017c075017e24f42278933001a24bc48b805503e63d5c3a6877b05e61d3c2c5802f126e003449782d3013221aa0f9c1cd01fb0b4c76d886a817f01d4227856b0c4e1b0407e84db0b322674517878303e61bdc02980bf0922126c24f870a817f189c3c68769001a05ec61981ab017e14a452d40fd8cc21b04006844f00ea0154112870f00aa0bec17a80fd132202547ab8c7f0ef61d3c04c802f132d1c3e02a86270f4a1d341698db501fa227c0248a15035602647d286c68d830034227807500aa1b04112470b9492296c4fd88a88d83073400686c10e073b6c0bd46c1839a155c31f862705a6095676d86c111060ff417d89f90bea1f2c76142258c4e280c506898f064a0bec02b8ef91dfe1eec1c383fd14121d3c0178a071302367444d8a0b01da089203ac075089e00341688947129e254c12a891880eb0b4403a46fb8d9617d203ac44f0df6198431380f105f21e7408a8d3100e91bee00681cd01e20b5476d82191166044c7848de500010b0e34c82c28df30bdc17d892e85c317c41708e4c8aeb15d412f46f585a622aa374c5e301691b8e06a8e188d9b14041fb46c191063be444f42e185c217da353c1130001182e0788000869f0be41a7458b85f60bdc498436385e20bdc4de4099833e194c17f81a90b5a178c2c58363013217c435585f50c3e188430585cb1f42160c2458e171b5e379a199c3331cd5044606b81108acb0cec25a86eb0aca10c421986a68ad30cec03484b91736150c2188d24814f195c2e78569014e04bc34f46a783d207640134569867210440af82e71a320dea2b2c5650ad2187c35346b39f0e12942768810801b003433cc67917111ac65ee82368d5b177c78c445f88be17ba348cabd092a2afa2f6cf7312d1022e425808a8aeb3e641304125824a214c1e4426984d21462259c545063911f66128026882b2b2424c88cc86bb1acc7068afe86ab3b8c01a809101260dfc53183138032117a162c87b11ba01dc44942c39dc600d41c24195832a2c0424c88ec832b127c24888f682eb0e2439e411585f203c413b40c98942125447b40c5897238643588aa28143241424d88ea80830cb42d4400d85fa0d7400683010502069c20a81ab035a02d42078e0f0bee17d433e85c10baa05841fa83f90a6205cc272848d00823534073816f05220d743138dc1189a18e405086830f961f3438680c5158227944b540c59d5e15d459040a18c72165c34187cb0f9a1c340508ac318362762050ceaf0aea2c8a020c16f0c4e18e402084db1d35010631c85970d061f2c08a86cd115621f447688951d8e237a006c35d0cb61be42ea800d0602357402086350142346c6a68291039a075c0738b7f080217dc33e85c10b9617ac1fc83fb07ea3444272810b01ee031431c84c300c2032434187cb0fa21c343b6847d1a3e148a064c6390b2e0dec1918d5f0eea1c3473f84b3044a2c62062c0e706ba195c0368123062a37e472a837f091a046c02c80c50b2e03240a583550d81032648688ff0f9e2372062c0c502961b04669865b0c09031647689011222241c46f83891b3d01061408301001a1be42ea835d0c4e010431c80c50cf217dc33e85c10b9617ac1fd83f51a221dc406481750cc21ba416a8a2b14b5))) (q (q (ReplayFast.packedGroup 6 0x1f1a02fc279042d012e27980fb05320c62017c2a5052a075c0ef81e703ca012c6a682b91cbe185c2d382970cce113c25181a30e362e641498131040e0c0c047805d0806066c76685f507fa0dd41bc836f0726018403c802f021603dc02f8ef48217279c4fb89b50c96054207bc3e3027a302c6468245191501e636f83e5190d017e47783971229012e14a81df03ae18d41528079057a076c5bb82fd06021c6c5bf814d035e03dc0858193015206d426180610266044401786cb016a17d41e983f507f613943398cb5192e328c6228cbd0096017a088c27f196e044437b41b580f205340d7819305c219dc31a80a901ee0c040ed8295056a039c0f281df03ae195c16681b5005e0a843658123032e0c5410783570bea37a4246837f0baa122c02c811b0c0a1f343e886c30eda052c4858e41120506d614a8079029a06bc0c982e10cee195c18081d7036a1234107c0f7056a18d415086cb062a0d5c1bd41b5852a039c15a807903b605340d780f7032618d41708677059a195c0f3830103ca075c15086cb0246065c036831506ae17d46f4837f0baa122c02c811b1ace18143e587cd0eea1b0c394814b121d053620e80671e623a842f241119bbe1c245c882d7195e083c0a640dd83ae18d435483150635032e252832d06ae0e0203cc295056a077c0eb8635089e03740da80cb02ee0a8408585710346064c0c4871b17320c0c1038519015201745e484030bea0de467c80610cb2308c26587710ce600bc65f8cb7188e168c03c40cb852a0ad40f281d70c6a128c06586710c2a187c2bc8110836b2e04227829503be0ad40f281e703ae073431a81231a76032c15080f7021615c40d1819306ae2e6410380a900ba100c2fa83fd06f20afc24186370a0206d40de86850fa21db429286850f961dd417483e104a906d631b82e90d0a1f2c3e887750eda149c12a83e1112226b416989f6819706bc0da80cb086d1dc665e8cc3188a331c6288cb48edf0ddc10b443f887e138a2edcb7707910ade4898b1b093a2d420cbc1970bb50a5668d8b87056e0a541088207033515c672f8009032615c21c9c0190c42185c311892b09163d1428b84f107263f7a3b4c2f317621f5a186c61d05720adc0ef8b770619168e66285a3196d1d9e4c48b4515ae1b3c58b47618f6a31dc63a46819a362e1c181414d829a1a021cbced311a50d666c98d6b1f31065e1cb80b480bf065c02f400f842e09e40eb81a9056a20bc02180f31d42081c1ac80b5001e34822d1c5a319911b7e64c8caf05821b7a13fcc47196e09fc65f4757936e271448e89c10d9e22223a4c19b042d1d1659a850916890ffe2e783fe8e8708744ee451997321462125c66f09e2092a3a0c42f0e6a0c44273463d8c7a12545ae472b940a282c0a98a028e3b1eb439543cf89da3afa1a1c71d146e125451d43418b9e0d046bd83cf068502ee05680ba8e7b0a7c1158c3f05dd1cd621787d51659135e19180e709ad1cc6439849110e91cbe43c849510e91a5e450849b114d162e08480f90c19152e00381e30ba22d8412f4543843a1a5a1aac69906a914862e58d3888f719c429041b98c5a2bea0a9c49b02a500960dc802485930bcc2c5420b8a96082a011c02305910cce2a1833285d3189c23d41c785d2071a396c62d1cb11cae314879c80bf02e402f46ab84fa3b822f6c2911b81009600b802487e726bc58a4195832a338208cc62d1de504362f6849b092a259206ac0d5073a04641f9400f8bc6003c35585f508760e5c2c184e0819706bc06380cb021a085a166c2910caa08241668635025e2cec1ac46df996e1b7c65747298a66188476c855a8533188c2198431053103ee19e832d01f615e4658472786be194c21681a5105512ee17882d5110d087e16a88b283e713cc0f9407b843e01ea09ac135097610cc7a94265894a099204bc097122e0bcc49840a18142126c25088b48dd31c9c3748a888e4f126c24a8a848e4b001c0f18d5703ee1c8e6dd8e7c8e4312e471d471f927e0bec4cf46f98df2263a38ec49b0e3312445234717839a3b6a389c4a510551c3e19d883a8e170cf4021845a84db12e422a84b904da0c72304c35f0c111bd652d849b14791bce24d849516051ba62488a948d37005c0ea8ade8d0717342ba465d850200ba21bc06707a31e2410b41c98e6a0722050c8bb093e2a22017c0a1005e272c5c4840d0e65018e0318505193d041e2c88f2e814310dc050802f033e0a4c1e840a1886e069c0178683014210dc004800d0c720f4408384030606008c5bc827d0bea0ff41bc836f0cba0b4c34d8597119a23ac4868ed311251a6e44a8911119e3b4c476465d801a197442485070a02120c54c8597152d1976006865c814301bc2cb80a087733ddc1dc83808d07067c21bc43708322e2421b841902de1a0c21b81ab083200343528ba90be91a0e017800d09ee0f4232ecaa90b2e2a9a2f2cf1b14c50f46006817b0b2e0f4416886f487a300340bd8597117e0b5450742518b96104c66c84f9066e09441e88599972e1f720b6ce93147d022e0b689ec807f00fc04540a198c2028227bc069080510de017800d080601a46be4403986e0862175c2eb02320ae21b1c4fb1a0a07ca149c10b09ee0ae419e832d0b4d07ce329835f094a10b40d2838e820f041c0f281d703e500be01781a705250aee0118437057d) (ReplayFast.packedGroup 6 0x19d438387a519a6030c246812700da074479a801f00a60c8c300821b0566039c22d867d0332042a036c0c3024e18cc036800f018612840e08edb11050706061848d021612340e082fd05860d4c10841c1869a12341618207042101b60078067091a266c036810b85860844345800280db019c007899b091a189c33685c1069a297472983231db60b0c7988219042217c47de88a7000601941b7818f038215c42d985b5056201b2061cedb00ce030c085800f0576153a251c00f069a28c2085c2dd0b2e0c3c0858edb092f0034251434d8b821a8a085c65d001a0d3400785c10d463cc410882190216267c5b2837910890e4e0e8895686cf0b5446d434d8b8e3dd2093cedb024e0034033865b19b60bf41b382dd024e0bf41a682d509950d9e1408211087206f41a9c18f00050d360078067024e00341878627069a1bd477d87ab0186125a1a6c12705fa003c033800d069a3bec31c869706a61284261434d8c4e1eac1a68392824f0c3c0938367094719742e085f10bba196c16882d51de90d9e093858b024e019c16880a105b9049e1b3865d0b823cc42f885dd0bc216040078113061e05ec1e882110b2e0dd45b2899f0946049c6294367801e019c1b3854f01870c1406181ae86cf003c033830d05b9019e0d5806686ab1adc47f429586ba0b720b9c00d0c4e0b743dd879d0da61ddc0b9889f11420a5476788ab0a6611220b9c49f028e265451387f71269019e0338cdb02e6058627986330bb205845e6417380ce346c089836705fa336c2d3800d083217645ca83551c1e0864798867d0b5e1ccc0b0800307ea08f40b98c7f075e1394641837718f232141d387568b4f271c18281ad05fa0c0405a808d081e005c2f980a31b790d9e0338cdb069310642ec8b9509563cc433e823d0e65048e25a84f30cae0d941718cf7065a043c01080d302460d9c28786be85770bf404b41e7932e0bec49b403b801e05ec31c81e7091a15341f386531142227c4358883064a01dc05f82c306be30ec1fe82bb00760d222d1cb990b11162e16882d505f221b22c0c2630e46097a138c2d305aa126450340d78c6619bc70c8aa3008a0c8c13880d68ae3189c16982d5028e24bc4c78fad1405153e16b82d305aa1be22a6c65b0b1e0b441ef43e785a60b5424f8a0485c30f9c45a41e782f60b7416b82e105a60b542a78a0280cf0a040338eb30cb9019e0f385d90bc60864033805c83cf17642ea84191c1e13dc5ca821103ce3cc433e827b0d1605840018bcd1ace39dc1d7401b9036006a26cc4ed0e8110c62768734836710c40d944d589aa13621edc42d0d650c2617c83da823b047418445278b2e1cb205fc62b017d11c631584708a4b07442d5414985ea0522038c17700e114661668156869b189c3d5851902a60d3438e45199266279450a44e39336264c0a9899488c70044231839a89970be4178886e895318cc25440db81b6098a261ca3b114e127c2a744a98cda171c3f444a394620c9451f4497933a3b7c49e44398d3202442fa8f311e3504be32b812f08722042248c5d5163d122e573849515d912162a085c30b7e1ab44e4443b884606e221bc42f0a3e2dfc21f43f18c3e162c67f4311812e0b7206ac6e31c322a8c18880d487cb10bc27683e486370c6c28f4097812e0b2417c83f087f710b42548657025a20421f9c2fd1b790f961f9843e87c708c413141d38876074a1f0c99305e6285200dc01b13350f4e191883a877b01dc4cd439793320bec49c4393926a279450b438185f20bc44a2432185f20bdc48c431b80fe035218cc2e109360c56166893a861b0284169869685d70b5c24f82e185c20be417b891e85c3265417d893485af0b5c17c82f710d10b5e44182fb10d50b3617d82f913350b1e1688a1c847b0fbc1fd853081b7097c06d80ab04790afe7ae865c856b125c43f42a1966a2d145ab8d2d15e9095612a88548533240c1c488e285271cbc2508292852f3e0458b4295864a394a149c49912e50a461488a9d0c8e2ad2148c6490c962cda13fc3bd161d09f659c8b53091e2c7212ac255094212544464255912212644f041078c1a041a122c50319cd08be173865c841f2d6c58e420d8c521f12103cb650005079e7018de50122024c10980ab002e08320f2c6151961077e19e851e83af16ec2de854d0735048e013812301a612120dac5331c59064e0828d4c82ab028c2dd41518bce16320a6c6910922126c56341338bba151c56e4111864a38dc767410b9c063bf404840fb963a175c58d40f7963a1d0c56240f38c2a184c19040dd8cde3c8a047c4110b8a33ea025c535003f18a47b6400f811e0bf400f808f00962e1c0078e5e81b32d4c2838b38801f01a40078402812b280417d898c811f007c0478d4d01e6346c1488069061a085c0aa82c701b9023e017801e809718d405485c10d4100be03482070805007e01781ad034e113c20c8b9508f22e2433585f51e6219f42ea827d0d02073402582fd05d603dc2f685811cee14c42468d4d01ce036427180fb003e245447188ef012a243a00fc10b0ece14dc00f80951576023c4b1401f92e22c245628ae1003e2c12085ca01131a2d5c59c8b1d045e2be207dc00d1acd03de01784190bea09f407b8680809700bc20c85f504fa1a040eb8f3108f2069c181804b0d4903de0eb804a811f1b3c5754079819e)) (q (ReplayFast.packedGroup 6 0xc320a4c14902ae27a44dd86b713c1052624a8759124226e40a489de80c71234006862903a234240f0801f0646039c29385330bfe115c30a81a900c6055c034815905362cf456886b71655018e24684570c2a1254034815905362b2c0318b2302fa25da14dc2090e422e0c2c6427f891a0bf41f2426d833e07b614082fd001a0c420f0c629072906ce1718eb9021e00840f881b283270bdc1c9411d99b234140c98657001a047400186d107f506ce66c8002831f06a4341416d829a043423680b682d3157c431855b034214e429d8445006203a4420832881af003c4ab834301ae007c6848535064a2c3431e8b008183008414d82011009010602080c0824f19a41ea8050821715e4136400b801e002a05bc6f304fd028627881690a91002e01d85510016165c32e819f092e05b2005c03b034e042c01d83970016049c05b847b19e5002e0858397031e00ec04485d31dd214340dd81cd03c2002c050848d036616a2050c6390cc627cc3d587a903da1dd43ae8cd30ab6157c29985ff064606443fa831880170e5c01d810b0c7214340e680a113e6002c0f6410b8216069c01d410b872e113c01d8629031e049c31984fb08f602a40f682e10756042c2508883192222721d5c44f072e00ec09384fb0c6602a40f6847b0c720c0c4f98279039a0842170c2d505a236244424127831e0eac16a812702a60b821d5c18f0e560b4c1708153113d0e5e0cf803a872b1e74578801e86330c641688fca8017068c7748229016a0e44202800a8143028416883488703172c6954353872216b21a4c697093e128451d410b9416067c085432b83aa0c7218ccd35141109a62468e6083db3e7402a41799cc212d40bc41198a6a046201dc44f0075004e2148012837f104419b84df0dd611dc5aa85da8093012450541919aaa1244775407d872a004430f807c830b0e5c17c839705ee248a0bcc3950b8a336419b8269032100ee2a8803a81971b4c0c2403b801e032c01d817901960b44065803b000607344a382f9102e2a041a684f7024d05e62cb865d05a20d3453f40cb8076032c32e85970945032e01d81ed145a280c31f893300060734169889f037e0c6402a8179102e27cc51482f5093628540348a270ce2032a18cc03b037e15ac25141ed8076280c16981ab113d06fe50182d309ee227a01dc03b037e197424b81e7869a13da0dfc03b0b2e19740b6c34d03d9042e250889a8077042c00181cd007605b417c82d105aa205c4ab8d09003e2304191853515663b0419581ab092a2aaa0b6c003039a00ec02a881702da06fc31c81cd13e63ad43b98cd31f2607b41408315012e153c24a867100d2032c0f341ed941e0b4c27b88aa837f18e400181cd13e60a0418c416d8006073440b81ab0502153a01dc10b00060734313803b05f20b4416a89571a12007c3ce848d06460c9430085351a620acc073816d037e20ac1a68aa90c7a2a620dfc8b5151a3b04374416d88ea06ac45a403b821600ec0b681bf00760bd40b6834d0b8e283c51082d3045a162c45541bf869a1c7a0b6c2810ad613dc2a7403b8076000c0e689571a12007c24683230bfe14d40b68aa3037e07b4551848b061b106c36341ed80060734684832312ae1234551801f0a6a17fc29986270f761d8c5078a5d14aa0b4c31e81e103aa3bac4558a4b0af211bc1c3880c837f0c8c00186271c0606fc24585150836312403b83ab19ce26620dfc6390c4e29741da8a5482db0c340b68ec106a500ee0df81ed007612a40d5854e8077000c01d85c7035a3e642ba841f0b4500ee38f81ab007507b600181cd0ad6218c3bc87b11df607b431984f3015107b60d583490a9906fe00181cd12ae34242468323064a06fc279845b03da010c21981ab021d06fe1f381ab05c1042e00181cd037e197408582d112a6205c14083208217197400181cd125e0154169886b021606ac49d81790ae224dc49f82650ca6260414086d119e106fe0df859709960b4427241bf837e0b4416a886d0b020c841c085c7045a162e0d485748b0306fc168858105aa21b400181cd0356055c684801f0c7a0c8c29a894b091625422c0c2d105aa21b44a48153035625320dfc92f05a621ac2b884ca819718cc21680cb184a194c0df82db004d15c62b584f68217042c0d5893a89cb0d344a844cb869a24fa261c3871dd5122e2528ec10e4d0e8e1c3821b0b7d047608e836486cf1b2c71d435386a6054c24a8a3686a71c6451d41b5885a1f940da845285630c94225421f8a021a52103c3891881070616886e883330b44458418f95e63f22093c2d1043d042e49a81531265019e45484a114b5000e001800d061e019c00787028007000c1878067001e336c381400385020c3c033800f1db610e40bd821105fa063c00180c3933a0b5444940678186198403340d78c4e1e7400f8d310c0214d41598a7f0746122a036c147030d019e14080c3001e019c03685191db6128416b406d8186189c03680d70216128476d88890f460b440e887791166218c66d88de8217035c03680671db60d9a06bc06d01861234093800f00ce196c31387bb05a21e8c16a86d30ef2042c76d825510d2221432b8cdb05fa035c44a8887111e149c407410b8186189c03387a30ef219d4383848d024e01b40e88f350216007c19186010566039c4158edb0525042e31387a30ef2) (ReplayFast.packedGroup 6 0x18c00f85510046035400981db05fa068c18080b501060a04007806b012e37ac04c86291d1d025e07d80f7041d01ae00786290f3a34c4096803300d60adc24e8e91122901ae314879d1a621eec3a78143007a0c8c2e584fd0b3a096c1e3403d889a39741928b131b95004e06a8063002617341808d110b0a04ba009c063001e154400986550412336c750803903e2008430480c08027008c031801f03b60bf406a844f001e0d84089862908721e740008d31025a00cc009882d093a06f40e881a111a5004e314879d1a62003c00982770286180c72e8557056500ce5218ac50d1a2772009c06b001e31c4084803d017239742aa8033049e0a1404b81cf13ba200c37b830b0025042631481430782394c58c40d58b823cc42f8841d0145008e0ed82fd023a018c00f844f001e008c08480d5085a195c252830118221b2c408867d0dc2345c1c740d5894a0352084c55106020a0460886cb0cfa17d400a8f1b035d008e2a881a3060202d404180231aba14aa011c1a3060202d40118657085a0424365835b094a17d46f484808213068c18084fb032e10c45bf838e8047068c18080b5004619cc36585f50baa18a419f402389f6008c018843702122dfc1968d0b022e3862041c00f0502336c75085e30416020a00ac3270caa0304104800f002a15e401381f1021a085422a837708b104be130826303760fca096ca6113ee0744230411d86021704608405189560142087c00f021d045e100876e822317140568391080e0f32084c10903bd043e0d38122802b082432a801500ca0cf440282150c4637fa086c29d01a604b2031c1ab00c5040e2138a2505f2256a074c0e913460bcc51240e985ee0bc44df40638aa23b2c0348063001e032476d844f05020814365806f0db209bc18985f4819301a40078301033e278c25881a901ae04bc05a811706b625642c1837c8097074402540bb8afe0c5a04dc5350419025e0e882af13ba04444e7408f94c2211c521406380c60a04081855100df003c0348edb0d9207c2018c4ed0061018e0cf8063079601bc2e6818f03521a6c1f9406f801e154425c80691db6085c10282010eaa0d9a031c5c1069a12e403489e30176028c2f8403d8c521e8c3bc886303c229aa018c42f087d007e0078097007a01bc0d38629011e007c16a8147093e24d451c80e105fa285a00fc06f012e12340d3803d00c60a04175801f0b1e05cc27a84110a621404363401f80de025c0d3803d00c6023c14082eb0cbe003431487bb0f3a1d3c00f888f18fe222c21281e108960a9c2aa8792803f18a43d18779006200340e8844303c2007c43184450a661124476408f812e123401e806f00c601442c782d5007a025c031806f091a01442c78281034e0bac0184051834e195c438869f05fa369a018c6290f461de4246800d0cb60af41d7873103a2110c0f0801f10c600c422280e90a7214ec0ca87db0fb21a3c19482090db60e9403b82c303f2308201ec06300de0a0404b81a70aa2123404d8337024e014401e808f037d026e0d9848d09e6000c38581f10042030408781e4808b069c279842f1c321aec022409780de0a0400681a7023901be007809700c60a0432d809b069206f417b81d10cb6018400681e1003e149c299844900dd026e04d8281001a0bf416e801b001a025c14080c9089e138a064c2dd05e6285c0a9844f07c1026e0318281001a0bf40c984bb05b9025e04b8063050218a4086814d0cbe03247de809b062a24ec45387bb0da6336403683bd1459026e006862909420b5c45285050f3a336434a8777000617540e6809b10c622aa064c14d0cbe043404b80630502003432d862905aa0b5c0648255111e2244282879d0d2a1ddc2ea8cd90136000c332889481930b542468633001a074422181e1003e0c8c07385270a66115c41586150c36188c16f80c90412241a064c2090191053608681ec82930b5c16e410d80c60a0432d84fb021a12340a88255085a33dc22986bb01f2053419180630502196c12a800d065a0eec17e814882a30434031828102a2123427d800d1f7a10b467b84530d7603e4191832d07760bf402a83c105e6006c250889c82a3123400682f703a2110c26b81e0821b025c140800d021a3bec16e87b30eda05444cd8e4113310546031828108f612ea086c2fd012e003414081931df60b743d9801b05e61db47208a1a812f10bc276810d091a1aec70c80630502154404b8045808a00840f88e61000504b61048e0a812f04342468aa3064638640318281001a196c17e8269025a095404b8149029b220c250899a82930b5425d83c1112d04b6086848d1c322a8c1918063001a110c7de809703121362086c281001a0474276866f00c60a0400682fd1df61eac3ba82dd003604347c484a5065a16840da410d9df61ea4669810d097636a44cb410d8f52334c17b82f31b52286204bc0f9021213b41dd839903123a5a031c00f0356067c140806304da123408680970cae04b418081a913c601a4408812f016a119408b835b000616741be410d891a035c04bc2fd012d035e32b812d06020fac0d485110169025e04b800d0c520af4267810d068605340e887a50cea1e8c00f816d1b6a1c1c3bc8533069606a40a48169074a035a0a4c6550412054208ec2fd0621018e17e8551050204740cf826d04fe18a404b814900c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1663358007059e00140d3820b149e047c51a807705f608fc009811d00b2123403681350daa2dbc33a4059834e08fc08e8a3500ee004c25a81351815001e00281a70cd6082c0098a1301d6001c02c8565156101660098a13034e0a041ee8013029a0be4316879d1a621ddc1598601096a15747d6832315062a8c0884007802600143358a13034e082c17c8a9d107a2a42002c005034e19ac105801300760b541698059001e28340898209000e0c3c6fb898f1406380c25f4059801e0b4c16a81a7002600ec2b28a0c800b003c1078013000a0b540d3803b1d762832002c00f041e069c335820b002606f41488a13153a03ac0b083df02262a442118ed70e8e1d4466987530daa001402c813d027e0a1c145811b14e904fe211862d069e1a4c0e6853d0a6a2adc7ae8ab08237004c54e8291037a0bbc5b2813718be08542bb84670d11016633581bd00260a44007820f1426069c10580eb02c20f7c0898a9d1522108c76b87470ea61d4436a800502361b14316856d037229d4349828700b204f60ad81f480b306f42b9820b001e004c50980eb153a0bbc5b2820100b214b4289814a823718b40098c870ada15cc2b7869318b63224153827b1e863162002c00f0026284c17c80eb153a0a44235811b027e061c0398227172e0504002836b06de04f411a414186da0dc41b48141046b0f24541422798fa2f5c1bc837718f631cc1d6844f1505085662785731895083e335801305a60b3c0d3820b001e293c08f816114860d8476b84930ea21b1420180590295082e10582cf05a6003c4a1420b8026255416a800f125d082607680eb1409072e0d28ab10396299a087c425021d081619d822e8407199c30981b68403004c201414f9146108c45387bf1e2a25bc1fe85d519d622a206fc14f16f204dc06f8e80816f02dc13e41f1801e28ec0f8801315120b3c66888e883e32c440098a8905a207c20fcc40306f23cc20f8c00f1475048610e828d024107b61fc83ef06f507961768dbc811f0d0c04741e18c3236b20e1c1c3090a0b9a0efc6ff0565073e32283b4837b06f40098ab5059e13dc48941bf9972094a0dec00f14d506ee2818ed0836b004c1678a908367073436a87070566004c144854b02e50696009817a832f141c3de8316832b124c24788a68327005c65d41918afa0d6c2558382807300e4426406380c63d544a1418f885614246ba418b8c5e17040c4c6a11e0d05ce4aa89b50fee2a0a0b6c94d00ee26b20b4cc8110d9057e7988686827b1d8409e8128819b002411c40978026002a01cc0cd02be00e402380190376025c20c86b1070a1b9c2e084ab02d9025e0b28169044e025a0b6c45f06fd025e0d18096819b18c42e480cd088e0592066c0cd02ca089c36540cd83761c6c0668e7282d300244114165837608d4766882282bf06ec00781f08023392c310801082ab0c947ab81cd014a2b944e3830507fa175410d80731c4e38cc1db41538c5a0be43d141518c561e8a0a6c1d1001e284a0a3c1d1051614dc179815b135e059439b8710825b226410e88d282470d7c32981a4822f22bc530849d1485043e3d587a90eba334c0c840fb83c61432064ce391131004e0078012814f032405386ea81c30cec1f88560802b366c6ad8014819317442a281dd0acd029e30f83470af1019e2828d451d5d014633784ef0ab1004e1408012808b078c187401380ce06ac0338117034e0aec0288ebb0006380c00680130c72011400986391c0600340538b5c808b01140a681131e1600045ae849f0589029e0538123029a044c785849f058a0002053c62700261abc17e841509320d5443d405180ce069c02880a700ce069c064805181c2019c028801309b6045c357810f029a3c2c1ae8423025a099c07d410f822e03840338045896a0112070c0e10442038403380c900ce029c070c10f022e019c0d380130882003431384db1e160b7424f887b11fe0bf407088cc821f019c0d38067021e029c08780c900cd043e08b8067002605340d38013028e043c357414d8d6a28f20a3c01309b6003422e82950223104427a84df037e044428d412f9c8602d2096c52f11e9029e25580a6819337dc064411d9bca380c10c409181222262064c41102be173c19c859919f50246471811306c2024425f8880818718b43dd874f0316127479581cd07a5025e365809680df172458384d3066a12ca033c679022e003400982fd040601bc06480c3023a019c16e411d8192035417e862700260b54466810d121901be00982fd0406045c006811d00de01a476d8019008e081410b86cb0df6166c1bf411d80f60b7208bc67903b6004c53e8a67002627f406a82fd16ae2b5c086c28b1789035e32187c6819312c406480d707f504262eb805481f70b5449e40f78a7a3a7a060ce8302a902e6191820c812f170405185ee810717042ef84c880d726340788b1c80c73d54496403d851618a45e240238c86141c011403383a20bdc0c5402b9ef20ab442140238846148c432876b027a26aa00fc85f1a860ad200ac5150055004e00f801303b6003c17e80e9060217346084013802611e40318013034e076c007801f004600541b04023802611e40ed801f00260bf400786290f761e743a78d310602008c019844f172a176401e867d091a08f435f402380c6004c00ac55109e6043c00a81608027) (ReplayFast.packedGroup 6 0x2ba027c00d009e22bc09488a91d7639a419d8c2b1f7a0b9c455822f0271013e26a84b7026e22a2006cd3b115e04a445486310b923aec006848d069210b40278d630e1e0cd402683cf038a034c408400d9a7622bc09488a90b920034450842d19b2129419d8335009a0f3c44f822f05ce2294043805507123312006cd3b115e04a445480df1d76229c31c800d021e3d24140812911521724318888302920bcc4ff889c821f34ec45781291152037c0068ebb114e1724318854105ce043c08b832f114a16c409780dd02910036457812911521eac75d88a70b9218c4313800d0cba150408788a5025e03744418edf10d5037e06f8efa8273042466a40af9142228c0ca8c2b1a46229c227889f015e22bc0a7813907fa029444182d705e6227409ec18b001104e645088a3032a190c6158849114d02be4518129115217240c6870d1e520c8c11780af199504de0948cf9115d04d645481291a7622ba097c8af0016011445441298aa2049a090c2991229045e41485628223004c55b40c38c5a3bba045c8e3194e220202cc021011500de5b18236800304ec009800f1426191414083dd0002299c01b8a2501d217244e581110baa17e43f68121160e150402a4037801e000453380238b9218c40c440018276000406182ff004619f46084023801e113c530813b0186004c1408629142619140948059022e39740df8a590046293c21a803682532984319847b0152018c1da87c70d9a296201bc00f089e00dc530813b018618a4009828107ba284c3228059022e397451581bf0a02296427083b1070e015c10540c381861704009800f14260a0407486290c8a044674e85f08187004c0078a13144a0a34140813b07ba18a45e28054806700ac002803301860b3c169800f14c1030e009890b15e6003c453403399f212dc0158033059e0014333864f11e618dc69b890711d2108c08880c3058204bc0948908825f0a24316853d0bae091c37e87cd0efe1a24233857a8253004c67c8d3703f1044600986670c9e04da061c005005600cc167801319f234dc1408403089e0ddc1bc88db006a04a479885f507ea1cca019c00f0056001400988a71a6e199c67c864f148e047c1408403089e0ddc1bc8a2d006a3cc42fa8733026e0fd4094402b800a004c01580330222030c556411180260b5408840c3800a004c01980c3050226b417b8111801e282a061c005002600cc333864f152a33e401580c3141620f425b81f08187004c333864f152a33e42468617057212dc073852f03e100ce007803280a30bdc7bc40338056030c01e81110c5233e424686670c9e004c09a8a0702721eec3a784b7150a03bc01981431d6226a41928a9300a204ba09cc01305ee0a044d441358056030c01e81110c5233e42468013026a008c5028f7905ee0a044d34135981a00f2088ccf90cce193c0098a97026a283408884b7151504d600986670c9e2a5c67c8617057212dc0738843151500f6061803d0263003c093403d802600f414089b4807b004c0078a130056030c558803d037a14d43148005029a0bdc019878d041a2a443e58323080635f46d48130807b003c0098a130056030c5588629000a0a041a683dd156e0bdc019867515221b5401e8a75055611ec0b980eb0415049e009800b02f5030e0078b890186199c67c861306e63cba061c02b0186004c50984a11396037c5ec40c38056113c093801305aa152c1ee82f70186082c07580770611030e2e482d501c2030c0da41319f122a72097c0131406044453c41278026280c16a8a82822312742838ca104ad01960b38256805700ac009812f116e049c461800b117a189c66c833b060e0194459830f1f12039c4368fad022104be00981271186001445d812f0cba18f4032c013024e230c0058065117904be00981271186002c45e87d30055049e606802a8223078c442402b8026001445d88b5005604444618d3b116e046e247862b1ef104460158013116a001445d849b001622f4318800f113625d415f865d045e078c2e18323067220e445c80dd10da044c09c8ee30c15037e2e485f7002619741178ecd069a02361ba83d08057004c03288bd0056002c461402b802622d43158005117634ec45b848f0cce210c30b802b01ce0ae444d40658026003c44d82f7008a2212002c0050002069c032866b110101963358001000a0194036c44f11c50196140800500020194335889880cb0e9400281a700ee003c08e866b000e10640b74005801e069c009800480bf0b3c5584059836a290a01bc013059628d2003c3610d4d000600781a700260004002c03b1d760692000c005095a003c0d681a7041600dc16780010a02143c2858a590b5a040c512815d06a1000620c81a7001e001425680130362044c1b08037059e001c03284ab035a082c29884f5146a023400080771346152c5ed858906b60dec24186dd026100de00284ad001e004c0038037034e082c50982f901d606b4108805900ba176202cca13095602cc205835b0a1e04bc1bd84dd090613ac27a8323152204c455286dd136606cc3a84037895606b40098279016a0d6c287848301be3872003c1ad000e017c05a400781660642002c00f000a19ac00382cf006e0a044d14037800e001433582cf149e069c105803714863b5c3a587ed048500de0d384f300b212d42088037024d)) (q (ReplayFast.packedGroup 6 0x20604d81bc80f701ec33e8025009233641f1407b809213b4279867d004a129c009809f001606f419d800f14fa0cb41918027094a336421681cd00f6009c2f2879680f70204081807a810308b42318575011a02b40eb40258026009c024842d094a020407c832d0716009204fc0490676009c00784a70026072a046c6131022207c35540498e263e24013801300920d9400781931afa1d22013c02719b212943898225011a027c07a842d124a0b6c6828edb0716345c1ab80f3090d027e1cf848907ad0236099801309ed009e0138d0519b2004c2e382310dca107c114830280f7026c5588b4f039e2d12013cd0519b2004c04f802717320232013c32d00f6027c0138105094a0cb421682db1a0a0c7439e8d17090614440d485ac804f10b416d8013071e19f412f8de3038e09d4181822b1252009a04fc07b065a027c0578f5f02560e2a057c3311d72129428b83ed08a1027e196832a80f701ec1b5832d03aa10b416d847c80f7004c66c8d0506b60234196842d05b6164c03d810b063a009c33e812b01ca079412f407b99b210b416d832d0b260dac7bb807b0c66008411582ef02e211cc109408d9ad2384c2c4825c80f73364009807b1a0a0d6476d407b894a004c338866d17321844216861d0c32189409187331b1900961088219004a031c13c807b0502023430782e5016a103c688819d173102362fa858706f501ee1ba8182804b113c0cd81ff0d82031c05a86fb03da08f40128b9908f635f2030c60704122524077892e808302ac056841d02bd00f602081ab00790106020800f0cb6023c00981c08083003c01e801300c212540204061807a1234030830f067607642b481e90af214fc69240618026002c007828e808300e4168808c807b19740308097000a003c03d8fbd007a1234187865b05ee0be412a829303ba07bc020403d9f7a0b44009803d04e218f445b40618cb60014030408d811a3344556408d8972002c55380ff159a0cec102830f153e0d043e9806903c604743908a7b15560ee40b68206809f18a435b4015814e030432688cf0096233404688d10bae14f400a404b8096029c060864d119e14d45c28015814e030432888b1017202ec327804f1192003c00682890c5a18dc18b87cb0f3e108c00a88c68097027c05c80a701821934467800f001a17242e685c1119a221c057804a8183199c05340bb99f2029a05cc66b014d027e053809f002a33e204fc0c1118e027c4668ebb009e123c05c88d1014e080c46280cb119e141c2eb8b8b01760e9c0cb40c18182029a04fc0b911a214dc463862b014e003c0ed800d116234ec4648423013e1d3c67c844f091a3dfc46240cb9a6e029a05cc0b9119a231c053800f001a17040ed88b10512191406f88c90cd6032c02740df9a76029a065c62b0846123c0c6870d0f3e154c79440b9801e003405380b9018334ec464408d811a029a05cc8c70846029c59f888705ee0b9c1918f851a81029e469800f001a004c0cc408d83b60b9c766834d011a2e22050c1e107fd016619d80a6807b004c5794033807a00ca02bc36507b5014e314867480931294393404781d60be40c040398502006e00d8a6119f21304019401b808e00e4173801b12760b340248a5d0c76189c02a85d71d35006e0248a5d0c4e025c52d86310b9201fc06e822100aa006c52881751459012602380391ef9011e04b8a5a80730ce401c401b859a006c004893a807300e44cd80470012013c00d80550c4e19d438a80130091011e18781cd145a266c01c80550646189c49d805700a60e2410e8a51009e076402c859080730c8c4cd86270b86150401c893b067228b418781cd018100e601c8339145900e61d280cb007227241ec85d5061e011c31c862703b202e410f80a08073150401c40cb8a82170c2dc85d50c72189c05c8e9a8183014c1d18056817314640cf8032811715042e182731a4e0e6c05980ad018101fe2e086310a8200e406e81c2809f003c50e807f15aa3344027407f802629cc00782c6809f232c00982cf14e500de7568a58802b12d425c84b701c2242c25288fb001e003400a80370c5a2204027891501c6240c281842b05f233a467386d711c5013e01b84b9001e003425b80e1002a220417c84b50c5a129447d890b01c6240c21585030f4a05f4673875b11a60e1c5bd815b002100de07084b7097200dc48a800f001a005444082f9096a18b425288fb12161704246878d031900de25c84b701c2003c01b80c9121e003400a888105f212d425288fb121614dc22780b90b3e003444082f90116013c28f80e700fe043c218870502b6032a027c59f0c5a240c090842b048900de25c84b701c2005400785c9160e1c3c734833b0fa60cd412885451c062e2401b840d083a3e842d6831b009d005625c80e1096e129447d84b51216037c2e68507002a0de405240df8972038425b80df121e003c25288fb096a226427d800d121618cc23d80a9122a04bc08b8902825f0bdc316848d037504a629b820c822f003446982f1051614dc2178551113204b406481470e6e139c3c58344821f0acc00982891185038625c81311cd22e241bc820081bf172407040af801a0bdc443800905ad021e00782d10019013e48a808b024204b4613400d809e003404381350cd602ba043cebb1a7602ba006c04f115e04a44548ebb001a) (ReplayFast.packedGroup 6 0x3d2454f403f850200fa016c00f0042282452c803b14a60a04016803f010a003c75d80391472126c14085c9010e000c27f8f0705ba022c32e402d801e0b4c037800c8057081416e402199f212dc25e8cd1095e0224010800f005600b4046c00111e100b64218157005a23f2044c00f011224e2016c01f005900fe2e48d03082606dc6fb83390666150401f8124810f003c043408999f2334425b84bd095e003451c8039003e2912043c28103090216707867b080217c2040c1c9052d007e076801e80ff0a7c119407b81d200240314077804a001a039c00102d101c6000801c80db33e42e485f706e63582030c64708750176007805d0002334447b405d80ba003c525405d837a004c1688a9880b7194c760835f08d21d52029c4f102d6068c0fb8d57045602140e9404993122d3c0a28ad6804f000401340358002239a015c02b077d00ce1688aa0805b0b3c54f402b80e2018416788768043239c1678a86803b00cc043800680330004003c01911c6001c002890b00a62454007800d0c5a00744818b2500420be4178888108f6029a010cce90bfa0ed200ec053122a00744878537000e003c006862d09da10bc071889901920bdc4af86f11a620aa4087401d808a001c00e8533160d007600c8053122a003c006889905ee18b43d187870b92001c6ad81210b2a169200cc00700a62454007800d0c5a0aac00a82f10032243c11181bd0a7a175c050812d1d3d0066007800d000e0aac00a82f10516172c27c8053122a18b429b801919da1e74378873711320734286401980a62454007800d000e0aac00a82f10c5a22040a986750dda1c1c38a805b05022262003c019000e003c006801d11020be41b0862d0cea1c1c08781cd00fd0066007800d003a220417c83610c5a006400385d3001e003400e888105f2014c48a8045121e097c10d8b5b0baa2b92003c00f001a007444082f906c218b40038019839a0172003c00711320064014802100e60c12014c3fd01490086471800f001a007444082f901850066003889911c623bc19183251e42243a003c8e3001e0074089836111020064029823f00ee024400380ab1dc61a647018093002e08dc62983a718ae31b41208c64803b003c0068053000a00740048015051601ea00ec01900a6007407d824b02410076487801911de014c2e680210ef61cec00e821b1dd20984471812100e60c9406e83b707fa383a00ec90f00421dec3a787730eca36d400c838711de00144858053122a003c0068e270baa00a447181211c8e13c447d801d1d2e00b400a40298be63ba429084090b11008600c838711de014c48a815511c613f4044850d0052368a00cc0190056086c4778053122a00844878df30f161ddc0aa806c8043173402981fb071a008405285f1081a16b46e6402b803200ac0e689c6805700640fb801911de014c48a800f001a243c29b802b05f2220477488e30b9a0c941308073063d00ae029891511de003c006862d0cea1d3438388e3021e3ba41b04019800a014c48a800f001a18b444c82f7003200ac0968249006900ae02989151132003c00682f70c5a00ac02480c91c5e14cc4264049801e003402480150516014c03dc915113218b45e2402b80a62264007800d05ee001431681cd006a014c48a8899001e0034316810d0029006644c8053122a00640e6807b025a00aa03dc1cd0093014c44c800f001a0bdc002862d006b00241b0805c8057003c04e800c803301ec00c800f001a014c48a8899000a00240968417121e172c1c0833900a6245444c800f001a0bdc024856704b2058c487401980a62454002807b001204b4477800f11c60204046809f006a2d7c00c83a109e20b6448780c90a6e00aa00cc0191f71027e0298005011a2454004812d001e305c0648b8907d220c2046c009019a08ec05987e08103014c48a800500f60024096800f0102306461380c912ba08ea040c053122a001403d8009025a020465288e31132003c00682f711de03245c483fd07661ce40a840818012033411d80ab1ec901ee44c8053001e0d84089800700f602040488093015a00641ce8c55048231aa040c00f06c2226403f800f001a0bdc316805c80f7003c00383611132003417b807b01020f141e1804916fa043a024c053122a2264007800d05ee18b406480490acd0206007811306c2315403fcd03019101ee007811306c2014c0488093015602b400b8019046e0e74631405d8e02043a029c5c100a6029c17f8c1080a70174007800d0502226417b807b121e1704316805300261c544618d330c8a086c4008e9a80bb0a0444c807b121e017422788e30b82187c2998547001e003417b820d00260c8c19285f708061b04477837908a501ee140844f03f61f4c007807f012101760e68f5d039a1704336800f001a243c064880b060a271c00a807304360bc402e88ef1b36356c44084cd1205017622788e3014a0ff423840498a6638ba015c325063d009e67c84c10019009600780018276004c01282cf05a60004013851d1a6e33e4201804106f217d4798802b17320172015c281001235f2013c025059e0b4c000866b0071009609d802a8017004c005836304ca009c0f984a5085a048c70c8d110a2d002e319807b015201ec1c7800f004e01240128013094e027c005832319b218cc6ac8193020602040e685cd01b5))) (q (q (ReplayFast.packedGroup 6 0x263400d8b53006213b458e8049167202dc00f84230089012600d84350a2213a41f483f50be500c6018851102fd00c60008b53006e263400d8b39087e00c42108b1d016e007c022c115000e040402a403d807a00cc00d801300a61c9201ec26b003500ce0008033006e003c02a806b15b2263417a8b1d0c5619d4383802503421c5c00340378096006a019c0e30037000401b800f0032006c56c8a0105e6015400881d1007a06ac000898d051618b45a986750f4a1c1c00982b3156e01ac0a28032807f073c088403d8002069c088800116a6003c02a8a010c5a006c56c82f3057a00f47b78b38806f00dc0d38001001e01543168a0100362b64179803f1672036406b403f802600dc01ec001156e191400d800f00aa18b45008ad905e61f1c3b485010d3a1cfa01bc001001e015401b806b00362b641458a0105e6004c55b8645061e272c0e685d503bd00de03780028037003c000801b16a600b60098ab700aa000416781ab000d006e009803500022adc01680010a3a002404a801b00d62adc144862d1402022c4af401b80022adc00d86450a3a002404a898d1402009400380010c5a0aac57c8fad0f8e039c198873e803700d4000851d01b22adc3228009012a1bba006c1450221000e03b8001801e113c000803f05a200340098037003605dc0018001007e0b440068013012e0a0427b84db007900fe00d8013012e00fc0988a0d05f20a0476d84f7007b0d3402d865d007a0b7201fc0130cb601c401bc07509ed006e009801b006e01cc04b894f0356055c497803f00de252201fc0130c4e025c4a7804506421e743a58d31061e07640e6863900d2126c7a4811b1b9608bc4a580e70b2212c44d240378cb600ae0cf80708037006c168803680370b4404b893d0002003401f865d00de025c49e8001001a011449a802b093606ac00d402b812e24f4009802a807f0b4404b893d061e07643e982e7126a0c8c2c8803f06e62e2201fc097127a0114000800d0356006c24d8069007e039c0ac812b126e3ca46a18e5a807f126c04b893d008a245c0a18023059100d600780548023023400882a503560062019c5e90041004604682a5003200cc59a8b4f00222b5c04682f10c5a3dba019c01300222ac40498049004213dc21a866f002212c404682a50ca61af409580691d8200fc10c838b00b500460198077001e06ac533819f13120be4010803516ae004417e8ab1051229f43228087098e2c5c212809e806b067c53380110356021c03284ff010a08b40448e310145004602f8b350022108c2158b17004205e401a807e80230044040807d13fa262417d805f00262ac459a86430122008404c8b4f0a0e1e7434a85d5001e299c03f80bd050502460408989166a142400889fd05f6035a040c091033e243a02fc00f00be0044040819d1311020604e8080813f339c6fe86948103003c533803300422c5c59a842b022a06ac040409d802227f40078a6705ee01f459a8033004210ac3a28b5719d2034203ec2e914fa00d621e80768067113c007807e8023003c008844f00fd00460088b57001e299c53e8b350ce200843a2842b00662d3c03e803513120aac7a88b1680fb2d5c0108745166a10ac0198b4f05421d8c3e88da8806700cc0d38af51d6e2622008c00f14ce29f459a801315620a2403e87450022069c2548989162e1f8c0d5890e802300842e3822d0c862d3c00885d50b7a0e1c56d8533031d022611685c70b7a38c41a9401188560c5c05887cb02b61d74261801080fb01f403fc0190126262453382f914fa01fc58b80f10cea1c1c17e8ab10512022203fc4b909da10bc049898914ce0be453e8e1915461aec07380f500fe19d436a82f9049901fe276842f09ce136403f85b6813306ac03b4093801e067c00c405f94ce243c009805e812304ec0078018811b003c5334087969e0084046800f14fa021a046c6451ee20ea455840879a0a262400589fd05f60ed2042c9fd05ee18b417e8ab10c8a0bfc04c8e9a8097173402540338ba613d40194067893a03bc0334065810a02a2025c08501b900fe04282a2806b02144b04033810a19fa00cc127003100ae75d828117120ff401582d106420b72015c0390c72198c3d9876d0a5100860198d3b004201b40194021806619ac007803319a20084000800c804300cc6688013005600cc67c84b719a2021c046802100021342010c645006633e4246802103e223f408f8064804300d47e9802100960bc45714021810a3f4c0108961007e2362043c03319a2009447f403f9b5220dc723403380660084009800f00021ae400782d1004200de000819f001900ce00780210002067c003402d859e001a015c00111710086009802b005a003c01081fd010e00dc019897b154a2d145848289007e0a044f8403f81e2074468a403b864a03f41584033805600cc0164037805a00dc0158033807600ca01bc02b005a00845a28281004227c40e88aa50512003c0fe80870c8a1e8c3ce87791a6200dc159800701ce00fc0f38b48807f14dc73f8b75064610843608458805700b40158021050227c4552897b001e07f4043803f161203c416780070512090c045cd3101131c5c159403f859e01bc003402b805a00fc04482d11d76021c54f802b094201bc45c4089810a172475d8281000618e404384ff1e0e022c32e82d1150e) (ReplayFast.packedGroup 5 0x9400e81ab00ed00c601880d500ce003c03982810fda001c032810901ed00c6007803d0502005c02187ed02ca213c0038013192200da006c01303cd00060f88001007500260048013001a0a9402f8021003e113c01980110046012401881d1059e00d400e83231d8213da024c2a500be00fc0e680439db6000a01fc325006900ee19282b30efa1c143a7803a806b03540214023854a017c3168035009600fc38080228067007c152805f0c5a272c2ea8e98803f0a9402f800b0066007c227804e803f007c31687bb0da63b1a01ac05301e200fa006c00f004200d40068017009a17544e58011170a17d42e583fd017e0122026c0210fda017c0098e99006d010e094800680431294010833b060e2c1c387804d0a8a010c02b80d3020d0086252807f04ca020475c8cf70cfa00840388074810301fc21684a50d7a004c5c0407f894e0066007801880c7018c03ec00900bd01de01c8055011e3de2004c1a70502002403b82810b82002203dc0131add00ae007802a800b06ac00240779bde020c2d64075898a145a010c4ed004101c620680708047012414482f905660744011801080e70a040314019802613dc00c40718bc617ba02dc50107ee016a000c00113050046000801080df000403d406b80021e3a033c00103790196000875e80c70004074405f8002018a02dc0010ce501660008b0480ab0004527405380022b82027c0011505012e00089ce8093000451a404780022ba2022c00115dd00fe0008962807b000451240378002284a01ac001148500ce0008a90806300044ee402d800227da014c00114e9007e00089b4803700044f340178002268a006c0011285002e0008954800f000400b8021000e2b64014898d00162c74315801e8017000400d800d16a600a44c6800715b2005c010800b00b22ce40278010801b000400b8021005200344c64029806a000400b8021034e2d4c0038ad90c5a0bc401f400d800e003456c401f9d7a0442003c001005a001c00b80210036007c0d38b53001e015423d8b1d0052019a016c19f003f00040078055131a0be400b801f0c8a18b401080310002003c0164031876a2d4a00fc0010221005e00080771db6005c00d801f09da00c40ea810a8063003c01e8018803f00040e6803d002218a401b80350002263417c806b0cea004c3838b31156d005e0188001006e26340078055003e056c01e80110c520be433a86d5008e001c00b80c48063000401b898d001e015400f815b007a004431482f90cea1b540fa8b1c803f006c019801f00aa07ac5c3401f8002007c018803305fa2adc16781a9000d00c62d68032803f000404c8001006e)) (q (ReplayFast.packedGroup 4 0x46000806d001218b467c848d11260144482400f8002002467c848d1efe14d43a38061027a0052006c00300122234472805d11ea0bdc0e883250135002e00080031a6e01b4004862d004a235446f88d711ba222445984230232393a004c001001e009a003c00100f634f2001cc0d000300142278013000200947508069003900060008281001a000c53e806300260d34010800700b601e2003c013069a001c0158003050200340318a7d0022002400c801703a2006c014847f0015006e001800d14fa000414080630032005c01080cf00220024009834d000e0004010801b00d61f1a00dc21d0a4a34ca00cc0010042011c7b78044802f000401080551ede00e2004c0030502018c00082810042006c3218003002e18b400487c68027000c000802100ce00640038005050201bc0068a7d003e006c009802c803f00340018019000a0a040378067000e29f43d287650022000401086410bae1a542a1805b00d5006600087d30031004e2eb8f148007000421e8002801300b4283801a8003004c0008025005e0072000c043001e0a040068025003a0044015805f006207343f6800905fa06ac00f80cf0512113c011803f00021f9c02c400d804a007400689cb17120fbc034821704f617ec2f54031801e0a04018807d050200c4004800f0fda) (q (ReplayFast.packedGroup 1 0x469b806d001218b467c848d0cd634ec66881db000e0a040058025001a0044001800f120e014444a40038002000c004862d19f212340f880511115) (ReplayFast.packedGroup 0 0x8cd1000a001c0018041035d001e69b80008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30256 : (runProg 6 (evenMask 217) (s30256,get4 s30256 0) p30256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h79 h84 h88 h94 h96 h100 h116 h120 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u95 := (R (R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96) u128 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u16 := (R u80 Z758 80)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s30256 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4239,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),Z5308,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6900,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R u57 Z2946 57)⟩,⟨⟨Z288,Z4749,Z288,Z288⟩,⟨(R (R Z1205 u20 20) u56 56),Z5460,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2236,Z7160,Z2236,Z2236⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z480,Z4878,Z480,Z480⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5756,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,Z2401,Z3566⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z5038,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z6192 u88 88),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2655,Z3793⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4291,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z5335,Z1046,Z1046⟩,⟨Z2083,(R Z6969 u116 116),Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z314 7),Z4789,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z5482,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2261,Z7373,Z2261,Z2261⟩,Z3355⟩,⟨⟨Z514,Z4928,Z514,Z514⟩,⟨Z1706,Z5790,Z1706,Z1706⟩,(R (R Z2475 u46 46) u64 64),Z3644⟩,⟨⟨(R u80 Z797 80),Z5204,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1922 u69 69),(R Z6408 u88 88),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2731,Z3837⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5378,Z1077,Z1077⟩,⟨Z2136,(R Z7025 u116 116),Z2136,Z2136⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z361 71),Z4809,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1349 28),Z5545,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2288 100),Z7804,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3432⟩,⟨⟨Z555,Z4948,Z555,Z555⟩,⟨Z1755,Z5821,Z1755,Z1755⟩,(R u121 Z2538 121),Z3690⟩,⟨⟨(R u65 Z849 65),Z5258,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1956,Z6602,Z1956,Z1956⟩,(R u126 (R u120 Z2800 120) 126),Z3877⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4679,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5401,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2196,Z7110,Z2196,Z2196⟩,(R u28 Z3091 28)⟩,⟨⟨(R u65 Z430 65),Z4855,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5715,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2342,Z3505⟩,⟨⟨Z620,Z5008,Z620,Z620⟩,⟨Z1805,(R Z5988 u88 88),Z1805,Z1805⟩,(R Z2607 u116 116),Z3738⟩,⟨⟨(R u84 Z902 84),Z5278,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2855 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4254,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z952 84),Z5319,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u120 Z2059 120),Z6912,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2950 121)⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R u57 Z1239 57),Z5466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z7169,Z2240,Z2240⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨Z484,Z4885,Z484,Z484⟩,⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u63 Z2413 63),Z3583⟩,⟨⟨(R u80 Z679 80),Z5045,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1879,Z6246,Z1879,Z1879⟩,Z2659,Z3803⟩⟩,⟨⟨⟨Z35,Z4306,Z35,Z35⟩,⟨Z1053,Z5364,Z1053,Z1053⟩,⟨(R u57 Z2093 57),Z6977,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z319 71),Z4793,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1291 28),Z5489,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2272,(R Z7510 u116 116),Z2272,Z2272⟩,Z3375⟩,⟨⟨Z519,Z4932,Z519,Z519⟩,⟨(R Z1734 u36 36),Z5796,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3651⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z5213,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1928,Z6432,Z1928,Z1928⟩,(R (R Z2743 u54 54) u61 61),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4603,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨(R Z2159 u46 46),(R Z7034 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z367 71),Z4817,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 Z1386 95),Z5553,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2313,(R Z7851 u116 116),Z2313,Z2313⟩,Z3446⟩,⟨⟨(R u28 Z566 28),Z4956,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1763,Z5833,Z1763,Z1763⟩,(R u121 Z2547 121),Z3708⟩,⟨⟨(R u65 Z856 65),Z5262,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,Z6680,Z1972,Z1972⟩,(R u126 (R u120 Z2809 120) 126),Z3881⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4734,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1135 7),Z5408,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z7120 u88 88),Z2212,Z2212⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z446,Z4861,Z446,Z446⟩,⟨(R u95 Z1484 95),Z5723,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2347,Z3524⟩,⟨⟨Z632,Z5014,Z632,Z632⟩,⟨(R u100 Z1846 100),Z6029,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2612 u116 116),Z3759⟩,⟨⟨(R u84 Z906 84),Z5285,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2007 71),Z6885,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2864,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4274,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),Z5323,(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116)⟩,⟨(R u100 Z2067 100),Z6925,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2954 121)⟩,⟨⟨(R Z297 u69 69),Z4777,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1265 121),Z5471,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z7267,Z2245,Z2245⟩,Z3320⟩,⟨⟨Z488,Z4894,Z488,Z488⟩,⟨(R u65 Z1692 65),Z5772,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2438,Z3593⟩,⟨⟨(R u80 Z689 80),Z5194,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1900,Z6268,Z1900,Z1900⟩,(R Z2663 u116 116),Z3809⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4406,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z5368,Z1064,Z1064⟩,⟨(R u121 Z2117 121),(R Z6986 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z329 71),Z4799,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1305,Z5497,Z1305,Z1305⟩,⟨(R u100 Z2277 100),(R Z7639 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3386⟩,⟨⟨(R Z540 u79 79),Z4938,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1743,Z5802,Z1743,Z1743⟩,(R Z2501 u128 128),Z3670⟩,⟨⟨Z811,Z5217,Z811,Z811⟩,⟨(R Z1946 u46 46),Z6472,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2757,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4631,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1093,Z5390,Z1093,Z1093⟩,⟨Z2177,Z7065,Z2177,Z2177⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z404 1),Z4822,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1398 28),Z5567,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2320 u46 46) u61 61),Z3455⟩,⟨⟨(R u80 Z579 80),Z4961,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1789 u36 36),Z5845,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2560,Z3715⟩,⟨⟨Z882,Z5268,Z882,Z882⟩,⟨Z1976,Z6725,Z1976,Z1976⟩,(R u126 Z2816 126),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4740,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5421,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R (R Z7126 u88 88) u116 116),Z2224,Z2224⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z459,Z4868,Z459,Z459⟩,⟨(R u62 Z1507 62),Z5738,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u126 Z2384 126),Z3534⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5019,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1853 100),Z6038,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2620,Z3764⟩,⟨⟨Z915,Z5290,Z915,Z915⟩,⟨(R u71 Z2016 71),(R Z6890 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),Z5331,(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6953,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u7 Z305 7),Z4782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5476,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,(R Z7288 u116 116),Z2252,Z2252⟩,Z3326⟩,⟨⟨Z492,Z4922,Z492,Z492⟩,⟨(R u65 Z1700 65),Z5779,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2452 u79 79) u127 127),Z3620⟩,⟨⟨(R u7 Z720 7),Z5200,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1914,Z6284,Z1914,Z1914⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4539,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u69 69),Z5374,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2125 121),Z7012,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z337 7),Z4805,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5535,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u100 Z2283 100),(R Z7720 u88 88),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3425⟩,⟨⟨(R Z545 u79 79),Z4944,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u100 Z1750 100),Z5812,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2515 57),Z3675⟩,⟨⟨(R u65 Z840 65),Z5226,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,(R Z6508 u88 88),Z1951,Z1951⟩,Z2766,Z3873⟩⟩,⟨⟨⟨Z141,Z4655,Z141,Z141⟩,⟨(R Z1101 u54 54),Z5395,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2187,Z7091,Z2187,Z2187⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z422 65),Z4851,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5582,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,Z2332,Z3498⟩,⟨⟨(R Z596 u92 92),Z4975,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1794 100),Z5890,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2581 u54 54),Z3722⟩,⟨⟨(R u84 Z894 84),Z5272,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1986 7),Z6744,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u63 Z2840 63),Z4009⟩⟩,⟨⟨⟨Z268,Z4744,Z268,Z268⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5455,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2232,(R Z7150 u116 116),Z2232,Z2232⟩,(R u126 Z3198 126)⟩,⟨⟨Z473,Z4872,Z473,Z473⟩,⟨(R u62 Z1519 62),Z5748,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u126 Z2391 126),Z3550⟩,⟨⟨Z657,Z5025,Z657,Z657⟩,⟨(R u100 Z1862 100),Z6104,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2633,Z3780⟩,⟨⟨(R Z941 u20 20),Z5298,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2022 71),Z6896,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2935 57),Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4245,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),Z5316,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6905,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u57 Z2947 57)⟩,⟨⟨Z289,Z4768,Z289,Z289⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z5462,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2237,(R Z7161 u116 116),Z2237,Z2237⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z481,Z4881,Z481,Z481⟩,⟨(R (R u95 (R Z1605 u79 79) 95) u127 127),Z5757,(R (R u95 (R Z1605 u79 79) 95) u127 127),(R (R u95 (R Z1605 u79 79) 95) u127 127)⟩,Z2402,Z3568⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z5040,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R u100 Z1869 100) u116 116),Z6224,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2656,Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4295,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,Z5336,Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z6974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z315 7),Z4790,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1282,Z5484,Z1282,Z1282⟩,⟨Z2269,Z7392,Z2269,Z2269⟩,Z3357⟩,⟨⟨Z515,Z4929,Z515,Z515⟩,⟨Z1712,Z5791,Z1712,Z1712⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3645⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z5206,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1923 u69 69),Z6418,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2735,Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4571,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1078,Z5380,Z1078,Z1078⟩,⟨Z2145,Z7026,Z2145,Z2145⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4811,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u95 Z1378 95),Z5546,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2291,Z7837,Z2291,Z2291⟩,Z3434⟩,⟨⟨(R u28 Z556 28),Z4950,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1756,Z5824,Z1756,Z1756⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨(R u65 Z851 65),Z5259,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1957,(R Z6622 u116 116),Z1957,Z1957⟩,(R u126 Z2803 126),Z3878⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4695,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5403,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2198,Z7112,Z2198,Z2198⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z431 65),Z4857,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5717,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2344,Z3506⟩,⟨⟨Z621,Z5010,Z621,Z621⟩,⟨Z1808,Z6012,Z1808,Z1808⟩,(R Z2608 u116 116),Z3739⟩,⟨⟨(R u84 Z903 84),Z5279,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),Z6869,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2857 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4259,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5320,Z958,Z958⟩,⟨(R u100 Z2061 100),Z6913,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z294 u69 69),Z4774,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1242 57),Z5467,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z7234,Z2241,Z2241⟩,Z3317⟩,⟨⟨Z485,Z4887,Z485,Z485⟩,⟨(R u1 Z1668 1),Z5768,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2428,Z3585⟩,⟨⟨(R u80 Z680 80),Z5047,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1893,Z6248,Z1893,Z1893⟩,(R Z2660 u116 116),Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5365,Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6978,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z321 71),Z4794,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1299 28),Z5490,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 Z2273 100),(R Z7518 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3382⟩,⟨⟨Z523,Z4933,Z523,Z523⟩,⟨(R Z1735 u36 36),Z5797,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2485,Z3663⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z5214,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,(R (R Z2744 u54 54) u61 61),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4607,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1084,Z5385,Z1084,Z1084⟩,⟨(R Z2161 u46 46),Z7040,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4819,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1387,Z5554,Z1387,Z1387⟩,(R (R Z2316 u46 46) u61 61),Z3447⟩,⟨⟨(R Z568 u16 16),Z4957,(R Z568 u16 16),(R Z568 u16 16)⟩,⟨Z1765,Z5838,Z1765,Z1765⟩,(R u121 Z2548 121),Z3710⟩,⟨⟨Z859,Z5263,Z859,Z859⟩,⟨Z1973,Z6713,Z1973,Z1973⟩,(R u126 (R u120 Z2812 120) 126),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5410,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,(R Z7122 u88 88),Z2213,Z2213⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨Z452,Z4862,Z452,Z452⟩,⟨(R u95 Z1485 95),Z5730,(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u126 Z2377 126),Z3527⟩,⟨⟨Z635,Z5015,Z635,Z635⟩,⟨(R u100 Z1848 100),Z6030,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2613,Z3760⟩,⟨⟨Z907,Z5286,Z907,Z907⟩,⟨(R u71 Z2010 71),Z6887,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2877 u127 127),Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4275,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),Z5325,(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6926,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z298 u69 69),Z4778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1268 121),Z5473,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,Z7278,Z2246,Z2246⟩,Z3321⟩,⟨⟨Z489,Z4896,Z489,Z489⟩,⟨(R u65 Z1694 65),Z5774,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2449 u79 79),Z3594⟩,⟨⟨(R u80 Z691 80),Z5197,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1902,Z6272,Z1902,Z1902⟩,(R Z2664 u116 116),Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4514,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z5369,Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R Z6988 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4802,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1313,Z5499,Z1313,Z1313⟩,⟨Z2278,(R (R Z7641 u88 88) u116 116),Z2278,Z2278⟩,Z3388⟩,⟨⟨(R Z541 u79 79),Z4941,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1744,Z5803,Z1744,Z1744⟩,Z2507,Z3671⟩,⟨⟨(R u1 Z814 1),Z5218,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6476,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2758,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u54 54),Z5391,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2183,Z7087,Z2183,Z2183⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z415 65),Z4824,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1404 28),Z5568,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2323,Z3456⟩,⟨⟨(R u80 Z583 80),Z4962,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1790 u36 36),Z5848,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2563,Z3716⟩,⟨⟨(R Z885 u20 20),Z5269,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1977,Z6726,Z1977,Z1977⟩,(R u126 Z2818 126),Z3955⟩⟩,⟨⟨⟨Z247,Z4741,Z247,Z247⟩,⟨(R u71 Z1167 71),Z5424,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2226,Z7145,Z2226,Z2226⟩,(R u62 Z3190 62)⟩,⟨⟨Z469,Z4869,Z469,Z469⟩,⟨(R u62 Z1509 62),Z5739,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2386 126),Z3545⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5022,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u100 Z1855 100),Z6040,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z2623,Z3775⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨(R u71 Z2018 71),Z6893,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u120 (R Z2928 u88 88) 120) u128 128),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4286,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5332,Z1023,Z1023⟩,⟨(R u100 Z2074 100),Z6955,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z306 7),Z4784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),Z5477,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z7336,Z2254,Z2254⟩,Z3328⟩,⟨⟨Z493,Z4923,Z493,Z493⟩,⟨(R u65 Z1701 65),Z5781,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2453 u79 79) u127 127),Z3632⟩,⟨⟨(R u7 Z723 7),Z5201,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u69 69),(R Z6288 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4562,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u69 69),Z5375,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2126 121),(R Z7014 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z340 7),Z4806,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5540,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2284,(R (R Z7721 u88 88) u116 116),Z2284,Z2284⟩,Z3427⟩,⟨⟨Z546,Z4945,Z546,Z546⟩,⟨(R u100 Z1752 100),Z5817,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z2516 57),Z3677⟩,⟨⟨(R u65 Z843 65),Z5228,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1952,(R Z6512 u88 88),Z1952,Z1952⟩,Z2767,Z3874⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4659,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1102 u54 54),Z5397,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2188,Z7103,Z2188,Z2188⟩,Z3071⟩,⟨⟨(R u65 Z424 65),Z4852,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5710,Z1447,Z1447⟩,Z2334,Z3500⟩,⟨⟨Z599,Z4977,Z599,Z599⟩,⟨(R u100 Z1796 100),Z5956,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2582 u54 54),Z3733⟩,⟨⟨Z895,Z5273,Z895,Z895⟩,⟨(R u7 Z1987 7),Z6760,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2848 u56 56),Z4011⟩⟩,⟨⟨⟨Z269,Z4745,Z269,Z269⟩,⟨(R u71 Z1174 71),Z5457,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,Z7153,Z2233,Z2233⟩,(R u126 Z3204 126)⟩,⟨⟨Z476,Z4874,Z476,Z476⟩,⟨(R u62 Z1520 62),Z5753,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2393 126),Z3551⟩,⟨⟨Z660,Z5034,Z660,Z660⟩,⟨(R (R u100 Z1865 100) u116 116),Z6108,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2639,Z3782⟩,⟨⟨(R Z942 u20 20),Z5299,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2023 71),Z6897,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57),Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4246,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z948 84),Z5317,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z2057 100),Z6909,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z290,Z4769,Z290,Z290⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5464,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2238,(R Z7165 u116 116),Z2238,Z2238⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z482,Z4883,Z482,Z482⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,(R u63 Z2404 63),Z3569⟩,⟨⟨(R Z677 u46 46),Z5042,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u100 Z1870 100) u116 116),Z6240,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2657,Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1050,Z5338,Z1050,Z1050⟩,⟨(R u57 Z2089 57),Z6975,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z316 7),Z4791,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,Z5486,Z1288,Z1288⟩,⟨(R u100 Z2270 100),Z7506,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3359⟩,⟨⟨Z517,Z4930,Z517,Z517⟩,⟨Z1729,Z5792,Z1729,Z1729⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3647⟩,⟨⟨(R u80 Z799 80),Z5211,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1924,Z6424,Z1924,Z1924⟩,(R (R Z2740 u54 54) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4574,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5382,Z1079,Z1079⟩,⟨Z2151,Z7031,Z2151,Z2151⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z364 71),Z4815,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 Z1384 95),Z5549,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2295,(R Z7838 u116 116),Z2295,Z2295⟩,Z3439⟩,⟨⟨(R u28 Z560 28),Z4952,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1757,Z5826,Z1757,Z1757⟩,(R u121 Z2542 121),Z3696⟩,⟨⟨(R u65 Z853 65),Z5260,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1960,Z6636,Z1960,Z1960⟩,(R u126 Z2806 126),Z3879⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4703,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1129,Z5404,Z1129,Z1129⟩,⟨Z2200,Z7113,Z2200,Z2200⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z436,Z4859,Z436,Z436⟩,⟨(R (R Z1471 u31 31) u61 61),Z5718,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2345,Z3519⟩,⟨⟨Z625,Z5012,Z625,Z625⟩,⟨Z1817,Z6020,Z1817,Z1817⟩,(R Z2610 u116 116),Z3756⟩,⟨⟨(R u84 Z904 84),Z5281,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1996 7),(R Z6879 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2858 120),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4270,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,Z5321,Z969,Z969⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6919,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z295 u69 69),Z4775,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1248 57),Z5468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7244 u88 88),Z2242,Z2242⟩,Z3318⟩,⟨⟨Z486,Z4890,Z486,Z486⟩,⟨(R u1 Z1672 1),Z5769,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2429,Z3589⟩,⟨⟨(R u80 Z682 80),Z5052,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1897,(R Z6252 u88 88),Z1897,Z1897⟩,(R Z2661 u116 116),Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,Z5366,Z1058,Z1058⟩,⟨(R u121 Z2112 121),Z6979,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z322 71),Z4795,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1300 28),Z5492,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2274,(R (R Z7520 u88 88) u116 116),Z2274,Z2274⟩,Z3384⟩,⟨⟨Z529,Z4935,Z529,Z529⟩,⟨(R u100 Z1740 100),Z5798,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u80 Z2487 80),Z3665⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5215,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1937,(R Z6452 u88 88),Z1937,Z1937⟩,Z2748,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4623,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1087,Z5386,Z1087,Z1087⟩,⟨(R Z2162 u46 46),Z7049,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z3046 121)⟩,⟨⟨Z387,Z4820,Z387,Z387⟩,⟨(R Z1391 u92 92),Z5557,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2318 u46 46) u61 61),Z3452⟩,⟨⟨(R u80 Z573 80),Z4959,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1787 u36 36),Z5839,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2550 121),Z3712⟩,⟨⟨Z864,Z5264,Z864,Z864⟩,⟨Z1974,Z6719,Z1974,Z1974⟩,(R u126 (R u120 Z2813 120) 126),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4736,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5413,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2220,(R Z7123 u88 88),Z2220,Z2220⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z453,Z4863,Z453,Z453⟩,⟨(R u95 Z1487 95),Z5733,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u126 Z2380 126),Z3531⟩,⟨⟨Z644,Z5016,Z644,Z644⟩,⟨(R u100 Z1849 100),Z6032,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2616,Z3762⟩,⟨⟨Z908,Z5287,Z908,Z908⟩,⟨(R u71 Z2012 71),Z6888,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 Z2907 120),Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4279,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5329,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u120 Z2070 120),Z6931,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z302 7),Z4779,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),Z5474,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z7280,Z2248,Z2248⟩,Z3322⟩,⟨⟨Z490,Z4899,Z490,Z490⟩,⟨(R u65 Z1695 65),Z5775,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2450 u79 79) u127 127),Z3596⟩,⟨⟨(R Z703 u94 94),Z5198,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1905,Z6276,Z1905,Z1905⟩,Z2665,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4531,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u69 69),Z5371,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2121 121),(R (R Z6990 u88 88) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4803,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1322,Z5501,Z1322,Z1322⟩,⟨(R u100 Z2279 100),Z7682,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3390⟩,⟨⟨Z543,Z4942,Z543,Z543⟩,⟨Z1746,Z5805,Z1746,Z1746⟩,(R u57 Z2509 57),Z3672⟩,⟨⟨(R u1 Z817 1),Z5220,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6484,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2761,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u54 54),Z5392,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2185,Z7089,Z2185,Z2185⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z418 65),Z4849,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1410 28),Z5570,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2326,Z3458⟩,⟨⟨(R u80 Z585 80),Z4964,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,Z2570,Z3718⟩,⟨⟨(R u84 Z891 84),Z5270,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1981 7),Z6731,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2825,Z3983⟩⟩,⟨⟨⟨Z265,Z4742,Z265,Z265⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5429,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2228,Z7146,Z2228,Z2228⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z470,Z4870,Z470,Z470⟩,⟨(R u62 Z1510 62),Z5741,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2388 126),Z3546⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5023,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u100 Z1857 100),Z6056,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2629,Z3776⟩,⟨⟨(R Z938 u20 20),Z5294,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),Z6894,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),Z4215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4287,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,Z5333,Z1032,Z1032⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z6957 u116 116),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z309 7),Z4785,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),Z5479,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z7337,Z2255,Z2255⟩,Z3351⟩,⟨⟨Z499,Z4926,Z499,Z499⟩,⟨(R u65 Z1703 65),Z5784,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2454,Z3633⟩,⟨⟨(R u80 Z795 80),Z5202,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1920 u69 69),Z6292,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u69 69),Z5376,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2128 121),Z7016,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z341 7),Z4807,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5542,Z1341,Z1341⟩,⟨(R u100 Z2285 100),(R Z7727 u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3428⟩,⟨⟨(R u28 Z549 28),Z4946,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1753 100),Z5818,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z2518 57),Z3679⟩,⟨⟨(R u65 Z845 65),Z5229,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z6516 u88 88),Z1954,Z1954⟩,Z2769,Z3875⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4667,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5398,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2189,Z7104,Z2189,Z2189⟩,(R u28 Z3080 28)⟩,⟨⟨(R u65 Z427 65),Z4853,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,Z5712,Z1455,Z1455⟩,Z2336,Z3501⟩,⟨⟨Z609,Z5006,Z609,Z609⟩,⟨(R u100 Z1797 100),Z5968,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2585 u54 54),Z3735⟩,⟨⟨Z897,Z5275,Z897,Z897⟩,⟨(R u7 Z1990 7),Z6767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2852 120),Z4023⟩⟩,⟨⟨⟨Z286,Z4746,Z286,Z286⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5458,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2234,Z7154,Z2234,Z2234⟩,(R u126 Z3207 126)⟩,⟨⟨Z478,Z4876,Z478,Z478⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5754,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,(R u126 Z2394 126),Z3560⟩,⟨⟨Z669,Z5036,Z669,Z669⟩,⟨(R u100 Z1866 100),Z6172,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2651,Z3783⟩,⟨⟨Z943,Z5301,Z943,Z943⟩,⟨Z2030,Z6898,Z2030,Z2030⟩,(R u57 Z2940 57),Z4233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z5318,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2058,Z6911,Z2058,Z2058⟩,(R u121 Z2949 121)⟩,⟨⟨Z291,Z4770,Z291,Z291⟩,⟨Z1235,Z5465,Z1235,Z1235⟩,⟨Z2239,(R Z7168 u116 116),Z2239,Z2239⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z483,Z4884,Z483,Z483⟩,⟨(R u1 Z1663 1),Z5761,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2407 63),Z3570⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z5043,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1871,Z6244,Z1871,Z1871⟩,Z2658,Z3801⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4299,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1051,Z5363,Z1051,Z1051⟩,⟨(R u57 Z2091 57),Z6976,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z317 7),Z4792,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1290 28),Z5488,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2271,Z7508,Z2271,Z2271⟩,Z3373⟩,⟨⟨Z518,Z4931,Z518,Z518⟩,⟨Z1732,Z5794,Z1732,Z1732⟩,(R (R Z2479 u16 16) u64 64),Z3649⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5212,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,(R (R Z2741 u54 54) u61 61),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4575,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1081,Z5383,Z1081,Z1081⟩,⟨(R Z2157 u46 46),(R Z7032 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4816,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u95 Z1385 95),Z5552,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2310,Z7850,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u28 Z562 28),Z4955,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1758,Z5830,Z1758,Z1758⟩,(R u121 Z2544 121),Z3707⟩,⟨⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,Z6656,Z1971,Z1971⟩,(R u126 Z2807 126),Z3880⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4715,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1132 7),Z5406,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z7114,Z2207,Z2207⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨Z440,Z4860,Z440,Z440⟩,⟨(R Z1472 u61 61),Z5720,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2346,Z3521⟩,⟨⟨Z631,Z5013,Z631,Z631⟩,⟨(R u100 Z1845 100),(R Z6024 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2611,Z3758⟩,⟨⟨(R u84 Z905 84),Z5283,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1997 7),Z6884,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4271,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5322,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u120 Z2064 120),Z6920,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z296 u69 69),Z4776,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1256,Z5469,Z1256,Z1256⟩,⟨Z2243,Z7266,Z2243,Z2243⟩,Z3319⟩,⟨⟨Z487,Z4892,Z487,Z487⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2432,Z3591⟩,⟨⟨Z683,Z5193,Z683,Z683⟩,⟨Z1899,Z6264,Z1899,Z1899⟩,(R Z2662 u116 116),Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4403,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1060,Z5367,Z1060,Z1060⟩,⟨(R u121 Z2115 121),(R Z6980 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z328 71),Z4797,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1302 28),Z5495,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2276 100),(R Z7628 u116 116),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3385⟩,⟨⟨Z535,Z4937,Z535,Z535⟩,⟨(R u100 Z1741 100),Z5800,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u80 Z2489 80),Z3668⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5216,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6468,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2749,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4627,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5388,Z1088,Z1088⟩,⟨Z2175,(R Z7051 u116 116),Z2175,Z2175⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z398 1),Z4821,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1397 28),Z5566,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R Z2319 u46 46) u61 61),Z3454⟩,⟨⟨(R u80 Z577 80),Z4960,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1788 u36 36),Z5841,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2551 121),Z3713⟩,⟨⟨Z873,Z5266,Z873,Z873⟩,⟨Z1975,Z6723,Z1975,Z1975⟩,(R u126 Z2815 126),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5420,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R Z7124 u88 88),Z2222,Z2222⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z456,Z4866,Z456,Z456⟩,⟨(R Z1498 u94 94),Z5736,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u126 Z2382 126),Z3533⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5017,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1851 100),Z6033,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2619,Z3763⟩,⟨⟨Z909,Z5288,Z909,Z909⟩,⟨(R u71 Z2013 71),Z6889,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u120 (R Z2925 u116 116) 120) u128 128),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4282,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),Z5330,(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116)⟩,⟨(R u120 Z2072 120),Z6947,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z304 7),Z4780,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z5475,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,Z7287,Z2249,Z2249⟩,Z3325⟩,⟨⟨Z491,Z4921,Z491,Z491⟩,⟨(R u65 Z1698 65),Z5777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2451 u79 79) u127 127),Z3613⟩,⟨⟨(R u7 Z716 7),Z5199,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1908,Z6280,Z1908,Z1908⟩,Z2668,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4535,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u69 69),Z5373,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2123 121),Z7010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3018⟩,⟨⟨Z334,Z4804,Z334,Z334⟩,⟨(R (R Z1336 u92 92) u94 94),Z5504,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2282 100),(R Z7683 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3422⟩,⟨⟨(R Z544 u79 79),Z4943,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u100 Z1749 100),Z5809,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2512 57),Z3674⟩,⟨⟨(R u1 Z823 1),Z5224,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6488 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2764,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u54 54),Z5393,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2186,Z7090,Z2186,Z2186⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z421 65),Z4850,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5575,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,Z2330,Z3491⟩,⟨⟨(R u80 Z590 80),Z4972,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u100 Z1793 100),Z5858,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2576,Z3719⟩,⟨⟨(R u84 Z892 84),Z5271,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1984 7),Z6741,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z2836 63),Z3986⟩⟩,⟨⟨⟨Z267,Z4743,Z267,Z267⟩,⟨(R u71 Z1171 71),Z5454,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,Z7147,Z2230,Z2230⟩,(R u126 Z3197 126)⟩,⟨⟨Z472,Z4871,Z472,Z472⟩,⟨(R u62 Z1518 62),Z5745,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u126 Z2390 126),Z3547⟩,⟨⟨Z652,Z5024,Z652,Z652⟩,⟨(R u100 Z1859 100),Z6084,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2632,Z3778⟩,⟨⟨(R Z940 u20 20),Z5296,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2021 71),Z6895,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4290,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5334,Z1044,Z1044⟩,⟨(R u120 Z2076 120),Z6965,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z310 7),Z4788,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1279 121),Z5481,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R (R Z7351 u88 88) u116 116),Z2258,Z2258⟩,Z3353⟩,⟨⟨Z503,Z4927,Z503,Z503⟩,⟨(R u65 Z1704 65),Z5789,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2459,Z3642⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z5203,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨(R Z1921 u69 69),Z6404,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2719,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5377,Z1076,Z1076⟩,⟨Z2131,Z7023,Z2131,Z2131⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z344 7),Z4808,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1344 28),Z5544,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u100 Z2286 100),(R (R Z7728 u88 88) u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3430⟩,⟨⟨(R u28 Z554 28),Z4947,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1754 100),Z5819,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2535 121),Z3689⟩,⟨⟨(R u65 Z847 65),Z5233,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1955,(R Z6524 u88 88),Z1955,Z1955⟩,Z2770,Z3876⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4675,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5399,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2194,(R Z7105 u116 116),Z2194,Z2194⟩,(R u28 Z3081 28)⟩,⟨⟨(R u65 Z428 65),Z4854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,Z5713,Z1464,Z1464⟩,Z2339,Z3503⟩,⟨⟨Z615,Z5007,Z615,Z615⟩,⟨(R u100 Z1799 100),Z5984,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2586 u54 54),Z3737⟩,⟨⟨(R u84 Z901 84),Z5277,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2854 120),Z4031⟩⟩,⟨⟨⟨Z287,Z4747,Z287,Z287⟩,⟨(R (R Z1203 u20 20) u32 32),Z5459,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2235,Z7158,Z2235,Z2235⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨Z479,Z4877,Z479,Z479⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5755,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,Z2396,Z3563⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z5037,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6188,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2652,Z3789⟩,⟨⟨(R u84 Z944 84),Z5305,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6899 u116 116),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R u57 Z2945 57),Z4235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30256 ok30256)
