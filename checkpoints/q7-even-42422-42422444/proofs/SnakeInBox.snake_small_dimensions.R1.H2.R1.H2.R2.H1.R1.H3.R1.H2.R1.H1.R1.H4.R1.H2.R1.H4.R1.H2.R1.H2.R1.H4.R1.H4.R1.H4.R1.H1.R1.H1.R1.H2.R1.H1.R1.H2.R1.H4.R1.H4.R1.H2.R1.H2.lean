import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s22029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682740776) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 7674521149379438624776) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348809) (lf 972878685991010346) (lf 53332287348809) (lf 53332287348809)) (lf 3375425)) (node (node (lf 95118293082253) (lf 7822338316140471222316) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564830) (lf 8781587002582412951560) (lf 1564830) (lf 1564830)) (lf 7181492323) (lf 3424633)) (node (node (lf 3691241495) (lf 954873077803057210) (lf 3691241495) (lf 3691241495)) (node (lf 48933166964805) (lf 828750302298767380) (lf 48933166964805) (lf 48933166964805)) (lf 13503516619794991923246) (lf 116557292929078)) (node (node (lf 14966841503) (lf 1117004865827766348) (lf 14966841503) (lf 14966841503)) (node (lf 5436465223) (lf 7674611231267590848538) (lf 5436465223) (lf 5436465223)) (lf 3219847) (lf 774704901707366428))) (node (node (node (lf 872488965) (lf 1035937872303685672) (lf 872488965) (lf 872488965)) (node (lf 7449600047) (lf 7969714090555602108424) (lf 7449600047) (lf 7449600047)) (node (lf 119311441764553) (lf 882809992917844030) (lf 119311441764553) (lf 119311441764553)) (lf 3244363)) (node (node (lf 1302673) (lf 1035922479141093420) (lf 1302673) (lf 1302673)) (node (lf 6644359235) (lf 7969660049559096819724) (lf 6644359235) (lf 6644359235)) (lf 16040911047) (lf 3441023)) (node (node (lf 1261056275651919880) (lf 1035944469373550650) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 14564270279) (lf 7305703368091958116372) (lf 14564270279) (lf 14564270279)) (lf 15906513073) (lf 126452897726522)) (node (node (lf 1351717) (lf 9150639019429028773972) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 891813892027105312) (lf 16040714439) (lf 16040714439)) (lf 3162383) (lf 1116978477548355612))) (node (node (node (lf 73735) (lf 126450683084840) (lf 73735) (lf 73735)) (node (lf 11879702701) (lf 8191102041038283653128) (lf 11879702701) (lf 11879702701)) (node (lf 6510321693) (lf 1071975470918910040) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 3288473613) (lf 136347495383094) (lf 3288473613) (lf 3288473613)) (node (lf 125908377182403) (lf 7231844329804901122060) (lf 125908377182403) (lf 125908377182403)) (lf 13355938164705535475786) (lf 85770967449628)) (node (node (lf 88521223397517) (lf 918844281589432392) (lf 88521223397517) (lf 88521223397517)) (node (lf 129206509478091) (lf 7010483406417541988374) (lf 129206509478091) (lf 129206509478091)) (lf 8121147479) (lf 963886877550231636)) (node (node (lf 126455515504774) (lf 9150639029324633423974) (lf 126455515504774) (lf 126455515504774)) (node (lf 102762974726248130400632900) (lf 7969741127546529169444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3391773) (lf 918820092333621276))) (node (node (node (lf 109960357789828) (lf 1116987273641377836) (lf 109960357789828) (lf 109960357789828)) (node (lf 1414164371881812010) (lf 7305766411889671651336) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14967038111) (lf 8191327255104513048646) (lf 14967038111) (lf 14967038111)) (lf 3539303)) (node (node (lf 14027071633) (lf 1026937269984591926) (lf 14027071633) (lf 14027071633)) (node (lf 56630151028807) (lf 7969849200743446724620) (lf 56630151028807) (lf 56630151028807)) (lf 7315497005) (lf 94561624227847)) (node (node (lf 6375612447) (lf 8634103157169387765832) (lf 6375612447) (lf 6375612447)) (node (lf 100344827939107644646129676) (lf 7305793441184017317910) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140754200232120) (lf 1053968765702455398)) (node (node (lf 1053937981860438154) (lf 6493920521460625080328) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 52232641470535) (lf 7969786164642314584102) (lf 52232641470535) (lf 52232641470535)) (lf 3391789) (lf 9150620974244193681436)))) (node (node (node (node (lf 286731) (lf 112155286781992) (lf 286731) (lf 286731)) (node (lf 1062946280693907596) (lf 5903651732698609958920) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973401673) (lf 882806693846089776) (lf 5973401673) (lf 5973401673)) (lf 3506497)) (node (node (lf 112710479093893) (lf 8486421102795223040044) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228358177) (lf 5682263784414951669772) (lf 4228358177) (lf 4228358177)) (lf 13134604257418382426180) (lf 3539321)) (node (node (lf 117658348609670) (lf 1053952271081603130) (lf 117658348609670) (lf 117658348609670)) (node (lf 48933166964745) (lf 7674566191972782178324) (lf 48933166964745) (lf 48933166964745)) (lf 131407411994831) (lf 6442893323)) (node (node (lf 270365) (lf 9150621000632472748108) (lf 270365) (lf 270365)) (node (lf 6375989323) (lf 7453340374375221149722) (lf 6375989323) (lf 6375989323)) (lf 3449251) (lf 7895981168451274506268))) (node (node (node (lf 4630814725) (lf 112156629106728) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 7010501413119470108680) (lf 11745452199) (lf 11745452199)) (node (lf 136354006221012) (lf 1071961177267748926) (lf 136354006221012) (lf 136354006221012)) (lf 3178833)) (node (node (lf 1433739) (lf 8634103141776224976940) (lf 1433739) (lf 1433739)) (node (lf 111063963566275) (lf 6125012663782550487052) (lf 111063963566275) (lf 111063963566275)) (lf 1892581) (lf 85770966892555)) (node (node (lf 10404098780955983101962) (lf 1026938369496236090) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 119310502109321) (lf 891813891221798932) (lf 119310502109321) (lf 119310502109321)) (lf 17248690353) (lf 136348770959418)) (node (node (lf 15369347237) (lf 9150611998930776129622) (lf 15369347237) (lf 15369347237)) (node (lf 53331750395977) (lf 999900283084193824) (lf 53331750395977) (lf 53331750395977)) (lf 3293455) (lf 85768349892636))) (node (node (node (lf 1122439) (lf 1053967664244621352) (lf 1122439) (lf 1122439)) (node (lf 1515669) (lf 7231916385199915925512) (lf 1515669) (lf 1515669)) (node (lf 1810645) (lf 8781532989073698357310) (lf 1810645) (lf 1810645)) (lf 3490145)) (node (node (lf 5435957257) (lf 109957605818422) (lf 5435957257) (lf 5435957257)) (node (lf 117111478853765) (lf 7969732107153134878732) (lf 117111478853765) (lf 117111478853765)) (lf 130307900137643) (lf 3624206347)) (node (node (lf 121506840682645) (lf 7896161336625625464904) (lf 121506840682645) (lf 121506840682645)) (node (lf 13893198019) (lf 7010501420816051503126) (lf 13893198019) (lf 13893198019)) (lf 974903) (lf 1117009264881107028)) (node (node (lf 26940786663433) (lf 792710508083281932) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237781) (lf 7010555471708161441828) (lf 121510599237781) (lf 121510599237781)) (lf 3211559) (lf 7896161312436369653788))) (node (node (node (lf 352267) (lf 963864884029112364) (lf 352267) (lf 352267)) (node (lf 499771) (lf 7453367386077380771848) (lf 499771) (lf 499771)) (lf 53332690018385) (lf 3539307)) (node (node (lf 1812127763) (lf 1026938369496236086) (lf 1812127763) (lf 1812127763)) (node (lf 98531217821735768226848774) (lf 8781623033578455236620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906726093) (lf 900814492534374444)) (node (node (lf 4228112407) (lf 7896161338824648720460) (lf 4228112407) (lf 4228112407)) (node (lf 112713566560397) (lf 7969885235038023893014) (lf 112713566560397) (lf 112713566560397)) (lf 1711431637323710524) (lf 774704900767809564)) (node (node (lf 26941055131685) (lf 7305577260705321746440) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441649815) (lf 909828290939273254) (lf 119311441649815) (lf 119311441649815)) (lf 3244337) (lf 900814488306286632)))) (node (node (node (node (lf 1106053) (lf 126450682773544) (lf 1106053) (lf 1106053)) (node (lf 3288719403) (lf 6051252706886319079432) (lf 3288719403) (lf 3288719403)) (node (lf 6510288981) (lf 7969849220534656024624) (lf 6510288981) (lf 6510288981)) (lf 3211591)) (node (node (lf 7527046280383705464964) (lf 954857685445673004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1441185969645944864) (lf 6272559594774731063308) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 13134604257418382180388) (lf 3391869)) (node (node (lf 5972877333) (lf 112156629106746) (lf 5972877333) (lf 5972877333)) (node (lf 48933703852041) (lf 7010501419716539875348) (lf 48933703852041) (lf 48933703852041)) (lf 16040960177) (lf 136348770959414)) (node (node (lf 88521290514576) (lf 1026937269984690260) (lf 88521290514576) (lf 88521290514576)) (node (lf 7449862223) (lf 7969732118148251156512) (lf 7449862223) (lf 7449862223)) (lf 3178761) (lf 9150359765465805717532))) (node (node (node (lf 13221568645) (lf 1117004865827602472) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 6494001586253917896712) (lf 16040583343) (lf 16040583343)) (node (lf 14966939803) (lf 972885284000301124) (lf 14966939803) (lf 14966939803)) (lf 3342673)) (node (node (lf 1695879) (lf 109955995090998) (lf 1695879) (lf 1695879)) (node (lf 55530505183301) (lf 7231817308207136849932) (lf 55530505183301) (lf 55530505183301)) (lf 2040037) (lf 117656804573195)) (node (node (lf 18143888236565) (lf 126450683084858) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027399305) (lf 7674728321559367811092) (lf 14027399305) (lf 14027399305)) (lf 974931) (lf 1035937874518523976)) (node (node (lf 56628003282983) (lf 1035953265466703968) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396644407632502259728) (lf 8191210140623480274976) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3408153) (lf 1116978477548388380))) (node (node (node (lf 1122313) (lf 94561892745260) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 855785093397463048) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 8191291221909447508030) (lf 14832803997) (lf 14832803997)) (lf 3424613)) (node (node (lf 9731940489) (lf 1117002666804314166) (lf 9731940489) (lf 9731940489)) (node (lf 125908377182341) (lf 7969759128750899150860) (lf 125908377182341) (lf 125908377182341)) (lf 1071986469458493610) (lf 116557292929064)) (node (node (lf 990879889489084564) (lf 8634031099575349706824) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679437) (lf 855785094336987158) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 125351037239307)) (node (node (lf 1333091880732508168) (lf 5460866824533992112136) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 120960776315028) (lf 7969849213937586257956) (lf 120960776315028) (lf 120960776315028)) (lf 3375401) (lf 9150539909450900865052))) (node (node (node (lf 1400971) (lf 1053936877918699564) (lf 1400971) (lf 1400971)) (node (lf 499741) (lf 8781532959386884407304) (lf 499741) (lf 499741)) (lf 53332287299617) (lf 3342703)) (node (node (lf 5704491029) (lf 126450683084854) (lf 5704491029) (lf 5704491029)) (node (lf 127008023044291) (lf 7305586274501646270484) (lf 127008023044291) (lf 127008023044291)) (lf 1941677) (lf 94564442800139)) (node (node (lf 10805829783) (lf 8634031101774372962380) (lf 10805829783) (lf 10805829783)) (node (lf 121510062301325) (lf 7010483408616565243930) (lf 121510062301325) (lf 121510062301325)) (lf 17181802716) (lf 918820090991149084)) (node (node (lf 59926403964965) (lf 8781316786604770230280) (lf 59926403964965) (lf 59926403964965)) (node (lf 118761685827734) (lf 1071957877524906022) (lf 118761685827734) (lf 118761685827734)) (lf 3473719) (lf 1035922479140667432)))) (node (node (node (node (lf 1597575) (lf 954873077803057192) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 7010483398720960593928) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 7969885249331675054128) (lf 66526963769417) (lf 66526963769417)) (lf 3408201)) (node (node (lf 385055) (lf 9150539918246993887276) (lf 385055) (lf 385055)) (node (lf 5033730115) (lf 7231790286609372577804) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 3539325)) (node (node (lf 2214764553) (lf 1117004865827602490) (lf 2214764553) (lf 2214764553)) (node (lf 114912455614661) (lf 7674593213570546450452) (lf 114912455614661) (lf 114912455614661)) (lf 17248936145) (lf 116553870163979)) (node (node (lf 10805805200) (lf 8486529211176512684116) (lf 10805805200) (lf 10805805200)) (node (lf 13893198023) (lf 7010528447911373914144) (lf 13893198023) (lf 13893198023)) (lf 3244301) (lf 954848888547098652))) (node (node (node (lf 11074183301) (lf 1053958868151468072) (lf 11074183301) (lf 11074183301)) (node (lf 3288719401) (lf 7305658325498614562824) (lf 3288719401) (lf 3288719401)) (node (lf 14765605018) (lf 1071965575314260038) (lf 14765605018) (lf 14765605018)) (lf 3473749)) (node (node (lf 7600842271574581133446) (lf 6442926134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 112713432342723) (lf 8191048000041778364428) (lf 112713432342723) (lf 112713432342723)) (lf 136354878750920) (lf 85771235573788)) (node (node (lf 18143888187405) (lf 1117018059967332410) (lf 18143888187405) (lf 18143888187405)) (node (lf 12175202411205714526218) (lf 7674755343157132083220) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 958565) (lf 112156629106695)) (node (node (lf 88859811120685952352403462) (lf 1117019159478976608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 941365585509941392) (lf 7969885240535582031904) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195163) (lf 900805693824106524))) (node (node (node (lf 79791760605864921497911300) (lf 94564442882092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1396180759832092694) (lf 972878683709308936) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6510338127) (lf 7969930296323065118788) (lf 6510338127) (lf 6510338127)) (lf 3359079)) (node (node (lf 10805715081) (lf 1026932871938015286) (lf 10805715081) (lf 10805715081)) (node (lf 8412670170696942895236) (lf 882806691430170636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315742797) (lf 125351036780551)) (node (node (lf 1302559) (lf 1026930672914923592) (lf 1302559) (lf 1302559)) (node (lf 59928820162629) (lf 972878684648833046) (lf 59928820162629) (lf 59928820162629)) (lf 206716307144792) (lf 128649974775819)) (node (node (lf 58827831861283) (lf 5682263782215928414216) (lf 58827831861283) (lf 58827831861283)) (node (lf 1761367) (lf 8191327236412815376420) (lf 1761367) (lf 1761367)) (lf 3195179) (lf 1053928081825988636))) (node (node (node (lf 80999653353768227677749252) (lf 900814489917128748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 516151) (lf 8781541966586139164680) (lf 516151) (lf 516151)) (lf 12986944727638820388896) (lf 3424627)) (node (node (lf 14295408773) (lf 1053967664244621366) (lf 14295408773) (lf 14295408773)) (node (lf 8486466157489772093574) (lf 7010456383720266088468) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1957999) (lf 1116987274916986924)) (node (node (lf 12819095707) (lf 9150548943038434689100) (lf 12819095707) (lf 12819095707)) (node (lf 8707854109071898132620) (lf 828753601236353050) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 210014640521278) (lf 1035913683047612444)) (node (node (lf 90673421238059478307651596) (lf 828744803935240200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53332287348821) (lf 7969885243834116915238) (lf 53332287348821) (lf 53332287348821)) (lf 3473723) (lf 112155286749224))))) (node (node (node (node (node (lf 286725) (lf 128649974431784) (lf 286725) (lf 286725)) (node (lf 130303739125901) (lf 7969669054559328321544) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769431) (lf 7969876238833885413418) (lf 66526963769431) (lf 66526963769431)) (lf 3408193)) (node (node (lf 112710479126669) (lf 7896125292435443646508) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819218590) (lf 8191327221019652587528) (lf 12819218590) (lf 12819218590)) (lf 1876069) (lf 3449251)) (node (node (lf 5838921751) (lf 963880277192015930) (lf 5838921751) (lf 5838921751)) (node (lf 40136939708425) (lf 7010483405318030360596) (lf 40136939708425) (lf 40136939708425)) (lf 16040943847) (lf 116553870131211)) (node (node (lf 1318945) (lf 8486529206778466173004) (lf 1318945) (lf 1318945)) (node (lf 6376005711) (lf 7969759136447480545306) (lf 6376005711) (lf 6376005711)) (lf 3318163) (lf 7379472334386467536924))) (node (node (node (lf 1409392645) (lf 1053952271081603112) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 8191075019440519381000) (lf 11879702699) (lf 11879702699)) (node (lf 136903762043093) (lf 891817192172601406) (lf 136903762043093) (lf 136903762043093)) (lf 3342667)) (node (node (lf 1433745) (lf 1053936877919010860) (lf 1433745) (lf 1433745)) (node (lf 13356277955) (lf 8191020978444014092300) (lf 13356277955) (lf 13356277955)) (lf 16040911015) (lf 3473791)) (node (node (lf 1261056276323024904) (lf 1053958868151468090) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 119310502125705) (lf 7674638249566820237332) (lf 119310502125705) (lf 119310502125705)) (lf 2105553) (lf 126450682773515)) (node (node (lf 55528357437477) (lf 1035945568885276758) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040845519) (lf 909828290536620064) (lf 16040845519) (lf 16040845519)) (lf 3211535) (lf 900805692213379100))) (node (node (node (lf 188423) (lf 128649974775848) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 8781397851398063046664) (lf 11879686289) (lf 11879686289)) (node (lf 6241820749) (lf 7305793463174249873470) (lf 6241820749) (lf 6241820749)) (lf 3342687)) (node (node (lf 5435957261) (lf 918844280247222326) (lf 5435957261) (lf 5435957261)) (node (lf 117111747322053) (lf 7305631306099873546252) (lf 117111747322053) (lf 117111747322053)) (lf 13355938164705535279146) (lf 85771235885084)) (node (node (lf 86322065875085) (lf 8412634141893413404744) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980291) (lf 7305631311597431685142) (lf 13758980291) (lf 13758980291)) (lf 8121147447) (lf 116557293027412)) (node (node (lf 126455515504774) (lf 666607519493423112) (lf 126455515504774) (lf 126455515504774)) (node (lf 102762974726248130400632852) (lf 7010528450110397169700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3490077) (lf 8412634117704157593628))) (node (node (node (lf 109960827576454) (lf 900814488306401324) (lf 109960827576454) (lf 109960827576454)) (node (lf 1414164371881811994) (lf 7674701293364533772296) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 122609909481630) (lf 3391851)) (node (node (lf 14027202705) (lf 1035944469373550646) (lf 14027202705) (lf 14027202705)) (node (lf 56630687899719) (lf 7969876222341210996748) (lf 56630687899719) (lf 56630687899719)) (lf 13429720636300764741676) (lf 94561624227851)) (node (node (lf 2080595991) (lf 9150611991234194735176) (lf 2080595991) (lf 2080595991)) (node (lf 100344827939109294114897932) (lf 7674728322658879438870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 893021) (lf 1053968763756265483)) (node (node (lf 128654404575370) (lf 828743704423596040) (lf 128654404575370) (lf 128654404575370)) (node (lf 52232641372183) (lf 855785095410728998) (lf 52232641372183) (lf 52232641372183)) (lf 3457325) (lf 9150638988642703196188)))) (node (node (node (node (lf 286739) (lf 116553870164008) (lf 286739) (lf 286739)) (node (lf 1062944631225090188) (lf 7231817306008113594376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901719) (lf 891813893100847152) (lf 8120901719) (lf 8120901719)) (lf 3522881)) (node (node (lf 112711552966797) (lf 8633995055385167888428) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259873) (lf 5903624713299868942348) (lf 4228259873) (lf 4228259873)) (lf 13134604257418382426148) (lf 3187075)) (node (node (lf 14362534022) (lf 1117002666804314170) (lf 14362534022) (lf 14362534022)) (node (lf 48933703852101) (lf 7969714097152671875092) (lf 48933703852101) (lf 48933703852101)) (lf 131407411994799) (lf 126452897726518)) (node (node (lf 6509830173) (lf 9150639015030982262860) (lf 6509830173) (lf 6509830173)) (node (lf 7449731147) (lf 6125057710773940551712) (lf 7449731147) (lf 7449731147)) (lf 3514795) (lf 774704904257503260))) (node (node (node (lf 9463472261) (lf 1026932871938015272) (lf 9463472261) (lf 9463472261)) (node (lf 12819226795) (lf 7231862342004387381256) (lf 12819226795) (lf 12819226795)) (node (lf 136354006221000) (lf 891820490707484740) (lf 136354006221000) (lf 136354006221000)) (lf 3211601)) (node (node (lf 1695883) (lf 9150611975841031946284) (lf 1695883) (lf 1695883)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (lf 15504023753) (lf 9060024331)) (node (node (lf 10671595675) (lf 1035945568885194810) (lf 10671595675) (lf 10671595675)) (node (lf 13490495625) (lf 936849887495585812) (lf 13490495625) (lf 13490495625)) (lf 1153052362329948336) (lf 963880280480464968)) (node (node (lf 15369281669) (lf 8634112172065223917654) (lf 15369281669) (lf 15369281669)) (node (lf 53331750363153) (lf 1071957877122252832) (lf 53331750363153) (lf 53331750363153)) (lf 3326223) (lf 1026906483658801180))) (node (node (node (lf 1237127) (lf 1117018059967332392) (lf 1237127) (lf 1237127)) (node (lf 1351829) (lf 7674638242969750470664) (lf 1351829) (lf 1351829)) (node (lf 1810637) (lf 7674737351848366751806) (lf 1810637) (lf 1810637)) (lf 3514795)) (node (node (lf 3288604689) (lf 1026930672914726966) (lf 3288604689) (lf 3288604689)) (node (lf 125908377247941) (lf 828753600296828940) (lf 125908377247941) (lf 125908377247941)) (lf 131407411765419) (lf 3892641803)) (node (node (lf 121506840682637) (lf 954873078608461896) (lf 121506840682637) (lf 121506840682637)) (node (lf 15772278987) (lf 828753600967917590) (lf 15772278987) (lf 15772278987)) (lf 7986798679) (lf 117656804655190)) (node (node (lf 26940786647049) (lf 792721503199559712) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311307415701) (lf 7969786163542802956324) (lf 119311307415701) (lf 119311307415701)) (lf 3227943) (lf 954848889352650780))) (node (node (node (lf 614411) (lf 94564442914860) (lf 614411) (lf 614411)) (node (lf 4094124077) (lf 7674728314962298044424) (lf 4094124077) (lf 4094124077)) (lf 53332690018337) (lf 3342701)) (node (node (lf 5570224147) (lf 1035945568885194806) (lf 5570224147) (lf 5570224147)) (node (lf 98531217821735768159698950) (lf 5903633724897170210836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726061) (lf 918828887084204043)) (node (node (lf 6375596055) (lf 954875277631717452) (lf 6375596055) (lf 6375596055)) (node (lf 130305886871693) (lf 7969930271034297679894) (lf 130305886871693) (lf 130305886871693)) (lf 2105581) (lf 85765531172892)) (node (node (lf 26941055131661) (lf 7453151213295266594824) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 936849888703545382) (lf 122609976533143) (lf 122609976533143)) (lf 3359031) (lf 918828887084204072)))) (node (node (node (node (lf 1138821) (lf 128649974464552) (lf 1138821) (lf 1138821)) (node (lf 3288719399) (lf 6125039683181291503624) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 7674728336952530599984) (lf 66526426865737) (lf 66526426865737)) (lf 3227975)) (node (node (lf 7527046286980976582794) (lf 8412670155297269645356) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 175925887369248) (lf 6493920523659648335884) (lf 175925887369248) (lf 175925887369248)) (lf 15906676933) (lf 3416479)) (node (node (lf 2214780937) (lf 1026932871938015290) (lf 2214780937) (lf 2214780937)) (node (lf 12101460473106039095364) (lf 7674584206371291693076) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2105583) (lf 109960223064122)) (node (node (lf 88521290514576) (lf 1035944469373648980) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027448523) (lf 6494001599448057430048) (lf 14027448523) (lf 14027448523)) (lf 3227913) (lf 85765799723036))) (node (node (node (lf 10000375941) (lf 116554675683368) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 828753600028393480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14899970250) (lf 1071964475802632260) (lf 14899970250) (lf 14899970250)) (lf 3342675)) (node (node (lf 1433759) (lf 112155286782006) (lf 1433759) (lf 1433759)) (node (lf 55531042054213) (lf 7305604284502109274124) (lf 55531042054213) (lf 55531042054213)) (lf 1876169) (lf 9060483083)) (node (node (lf 18143888236557) (lf 128649974775866) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270217) (lf 7969876226739257507860) (lf 14564270217) (lf 14564270217)) (lf 811091) (lf 1053952273028038728)) (node (node (lf 56628540153895) (lf 1053967664244621408) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027448525) (lf 7305793446681575456800) (lf 14027448525) (lf 14027448525)) (lf 3424537) (lf 7527172387765978988572))) (node (node (node (lf 4899020805) (lf 900814488306368556) (lf 4899020805) (lf 4899020805)) (node (lf 65424633159703) (lf 882806691161735176) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832738461) (lf 8191327250706466537534) (lf 14832738461) (lf 14832738461)) (lf 3457381)) (node (node (lf 10805715085) (lf 954875276826345526) (lf 10805715085) (lf 10805715085)) (node (lf 8412670172896167502018) (lf 7010555458514021908492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 129758144315562) (lf 117656804573224)) (node (node (lf 990879889489084556) (lf 9150539933640156676168) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535388921925) (lf 882806692101259286) (lf 44535388921925) (lf 44535388921925)) (lf 1693419988264583256) (lf 126452897726560)) (node (node (lf 1333091880732491784) (lf 828739306377019400) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 118761551593620) (lf 7674737337554715590692) (lf 118761551593620) (lf 118761551593620)) (lf 3408169) (lf 8486466129995403804700))) (node (node (node (lf 1663115) (lf 1116987273641410604) (lf 1663115) (lf 1663115)) (node (lf 4094009373) (lf 7674737322161552801800) (lf 4094009373) (lf 4094009373)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 10537312389) (lf 128649974775862) (lf 10537312389) (lf 10537312389)) (node (lf 7896134315035445444742) (lf 7674521155976508391444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676941) (lf 1026915279751708683)) (node (node (lf 12819112095) (lf 9150539935839179931724) (lf 12819112095) (lf 12819112095)) (node (lf 8707854109071898132676) (lf 7231844337501482516506) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449862207) (lf 954848888546983964)) (node (node (lf 26941055082509) (lf 5682272789415183171592) (lf 26941055082509) (lf 26941055082509)) (node (lf 999917878962077846) (lf 7231979452087373643814) (lf 999917878962077846) (lf 999917878962077846)) (lf 3522871) (lf 1116987273641295912)))) (node (node (node (node (lf 1597579) (lf 963880277192015912) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 7305631303900850290696) (lf 7449468971) (lf 7449468971)) (node (lf 6510288969) (lf 7969930285327948841008) (lf 6510288969) (lf 6510288969)) (lf 3457353)) (node (node (lf 81605370723245044590002182) (lf 963864884700430380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5570601027) (lf 7305577262904345001996) (lf 5570601027) (lf 5570601027)) (lf 61029808136231) (lf 3359103)) (node (node (lf 5972959253) (lf 963886874261880890) (lf 5972959253) (lf 5972959253)) (node (lf 119310502125765) (lf 8781397857995132813332) (lf 119310502125765) (lf 119310502125765)) (lf 17248936113) (lf 9328918586)) (node (node (lf 2617548835) (lf 8634103163766457532500) (lf 2617548835) (lf 2617548835)) (node (lf 14966972619) (lf 828759099197227040) (lf 14966972619) (lf 14966972619)) (lf 3260685) (lf 963856087936057372))) (node (node (node (lf 13221666949) (lf 1117009263874179112) (lf 13221666949) (lf 13221666949)) (node (lf 3288703017) (lf 7453232278088559411208) (lf 3288703017) (lf 3288703017)) (node (lf 1810525) (lf 972891881070067792) (lf 1810525) (lf 1810525)) (lf 3490133)) (node (node (lf 1187857) (lf 125351036928054) (lf 1187857) (lf 1187857)) (node (lf 117111478853827) (lf 8781343810401557757964) (lf 117111478853827) (lf 117111478853827)) (lf 1925227) (lf 918820094950866972)) (node (node (lf 85835946946058649289785356) (lf 1117019159478976570) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291179273090748661770) (lf 7969930269934786052116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958549) (lf 112156629106699)) (node (node (lf 11678310534) (lf 1117021358502264928) (lf 11678310534) (lf 11678310534)) (node (lf 5839167571) (lf 7969930276531855818784) (lf 5839167571) (lf 5839167571)) (lf 3244315) (lf 8486403079600620503068))) (node (node (node (lf 79174032212100) (lf 1026915279751790636) (lf 79174032212100) (lf 79174032212100)) (node (lf 1396180759362191382) (lf 999900281473581064) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510338079) (lf 7674755370644922777670) (lf 6510338079) (lf 6510338079)) (lf 3408231)) (node (node (lf 11879456905) (lf 1053954470104891446) (lf 11879456905) (lf 11879456905)) (node (lf 8412670172896167501956) (lf 909828289194442764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7315742765) (lf 126450682626059)) (node (node (lf 2214846491) (lf 1035937872303882312) (lf 2214846491) (lf 2214846491)) (node (lf 44535388872717) (lf 999900282413105174) (lf 44535388872717) (lf 44535388872717)) (lf 17249018073) (lf 136348502524000)) (node (node (lf 90068884478223274941366282) (lf 5903624711100845686792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775721031) (lf 8781623046772594769956) (lf 52232775721031) (lf 52232775721031)) (lf 3260715) (lf 1116978477548699676))) (node (node (node (lf 81000833945388945089052676) (lf 8412616112101741101100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228341815) (lf 7674755336560062316552) (lf 4228341815) (lf 4228341815)) (lf 6913040483) (lf 3252619)) (node (node (lf 116558702747780) (lf 1117018059967332406) (lf 116558702747780) (lf 116558702747780)) (node (lf 8486466157489704943750) (lf 7231817312605183361044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449960551) (lf 9060171830)) (node (node (lf 14966579355) (lf 1026932871938179148) (lf 14966579355) (lf 14966579355)) (node (lf 8707854107422429315212) (lf 6494019610548032061466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 210014103650366) (lf 1053928081825529884)) (node (node (lf 90673421238057828838834188) (lf 7010438362724686807048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48934106603593) (lf 7969930279830390702118) (lf 48934106603593) (lf 48934106603593)) (lf 3506491) (lf 116553870131240))))) (node (node (node (node (node (lf 548871) (lf 136347495350312) (lf 548871) (lf 548871)) (node (lf 792728653582860428) (lf 8191029983444245594120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510288983) (lf 7674737340853250474026) (lf 6510288983) (lf 6510288983)) (lf 3440961)) (node (node (lf 112711552868493) (lf 918828888426643500) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819218590) (lf 8781623031379431981064) (lf 12819218590) (lf 12819218590)) (lf 59930162520133) (lf 3473785)) (node (node (lf 84023517546408279781031942) (lf 109957605818426) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933703852103) (lf 7231844334202947633172) (lf 48933703852103) (lf 48933703852103)) (lf 16040943823) (lf 117656804573238)) (node (node (lf 270367) (lf 8634103159368411021388) (lf 270367) (lf 270367)) (node (lf 7449747535) (lf 8191120065332397817882) (lf 7449747535) (lf 7449747535)) (lf 3326211) (lf 7527046286976412385308))) (node (node (node (lf 2483134469) (lf 1117002666804314152) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 8781370829800298774536) (lf 11879702695) (lf 11879702695)) (node (lf 136903762043081) (lf 936853188446388286) (lf 136903762043081) (lf 136903762043081)) (lf 3391821)) (node (node (lf 1695889) (lf 1116987273641721900) (lf 1695889) (lf 1695889)) (node (lf 13624713411) (lf 8781316788803793485836) (lf 13624713411) (lf 13624713411)) (lf 15503777959) (lf 3506559)) (node (node (lf 1261056276323008520) (lf 1117009263874179130) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13490512009) (lf 855785094202769428) (lf 13490512009) (lf 13490512009)) (lf 2105521) (lf 128649974464523)) (node (node (lf 10773096719422698307588) (lf 1117010363385905238) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1712209) (lf 936849888300892192) (lf 1712209) (lf 1712209)) (lf 3244303) (lf 918820090991296540))) (node (node (node (lf 319495) (lf 136347495694376) (lf 319495) (lf 319495)) (node (lf 97318457409680) (lf 828759097586614280) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241820701) (lf 7674728344649111994430) (lf 6241820701) (lf 6241820701)) (lf 3408225)) (node (node (lf 2214731785) (lf 954873077803057206) (lf 2214731785) (lf 2214731785)) (node (lf 112713432342661) (lf 7674566187574735667212) (lf 112713432342661) (lf 112713432342661)) (lf 13355929156955920744490) (lf 1035913683047514123)) (node (node (lf 121506572230797) (lf 8486421118188385828936) (lf 121506572230797) (lf 121506572230797)) (node (lf 129206375243971) (lf 7969714098252183502870) (lf 129206375243971) (lf 129206375243971)) (lf 974951) (lf 116557561462868)) (node (node (lf 26940786663461) (lf 693631316280950796) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400518164) (lf 7969759141945038684196) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3522845) (lf 8633995046589074866204))) (node (node (node (lf 106507) (lf 918828887084318764) (lf 106507) (lf 106507)) (node (lf 11584834534455803985946) (lf 7969849198544423469064) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53332690051161) (lf 3441003)) (node (node (lf 1543675923) (lf 1117009263874179126) (lf 1543675923) (lf 1543675923)) (node (lf 98530627489893313900199942) (lf 7674737324360576057356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941739) (lf 94567328563244)) (node (node (lf 4228112411) (lf 9150620998433449492552) (lf 4228112411) (lf 4228112411)) (node (lf 114912724082885) (lf 7969876227838769135638) (lf 114912724082885) (lf 114912724082885)) (lf 892989) (lf 1117019159478976523)) (node (node (lf 128654538793098) (lf 7010429355525432049672) (lf 128654538793098) (lf 128654538793098)) (node (lf 122610110881991) (lf 882806693175001126) (lf 122610110881991) (lf 122610110881991)) (lf 3522861) (lf 94561624227880)))) (node (node (node (node (lf 548883) (lf 6442926120) (lf 548883) (lf 548883)) (node (lf 1062946280693858444) (lf 7305604282303086018568) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332425) (lf 972878686393663536) (lf 53332287332425) (lf 53332287332425)) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 9150503889449974857772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 175926021685296) (lf 6051198665889813790732) (lf 175926021685296) (lf 175926021685296)) (lf 13134604253569890156580) (lf 3219847)) (node (node (lf 2214780949) (lf 954875276826345530) (lf 2214780949) (lf 2214780949)) (node (lf 44535120437257) (lf 6272631656766815633428) (lf 44535120437257) (lf 44535120437257)) (lf 1076488969238724782) (lf 136348502523958)) (node (node (lf 6509830173) (lf 963886874932985940) (lf 6509830173) (lf 6509830173)) (node (lf 6375989319) (lf 6493992592248802672672) (lf 6375989319) (lf 6375989319)) (lf 3547567) (lf 8412490002516081475612))) (node (node (node (lf 10000343173) (lf 1035940071326973992) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 7674584199774221926408) (lf 16040452267) (lf 16040452267)) (node (lf 136354006204616) (lf 909834889216999492) (lf 136354006204616) (lf 136354006204616)) (lf 3244369)) (node (node (lf 1302663) (lf 9150620983040286703660) (lf 1302663) (lf 1302663)) (node (lf 55530236715075) (lf 828747003226963980) (lf 55530236715075) (lf 55530236715075)) (lf 2040039) (lf 9060139019)) (node (node (lf 86871888846986) (lf 1117010363385823290) (lf 86871888846986) (lf 86871888846986)) (node (lf 14564335817) (lf 7969849205141493235732) (lf 14564335817) (lf 14564335817)) (lf 974965) (lf 109957605818375)) (node (node (lf 125355869642884) (lf 9150621006130030886998) (lf 125355869642884) (lf 125355869642884)) (node (lf 101553310987325458780586000) (lf 7674701306558673305632) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927) (lf 1035913683047759900))) (node (node (node (lf 1368199) (lf 1117019159478976552) (lf 1368199) (lf 1368199)) (node (lf 12416491669) (lf 7969786148149640167432) (lf 12416491669) (lf 12416491669)) (node (lf 1810589) (lf 7969885257028256448574) (lf 1810589) (lf 1810589)) (lf 3375461)) (node (node (lf 5436088337) (lf 1035937872303685686) (lf 5436088337) (lf 5436088337)) (node (lf 117111747289221) (lf 7453232280287582666764) (lf 117111747289221) (lf 117111747289221)) (lf 130857723322570) (lf 109960223064104)) (node (node (lf 121506572181645) (lf 8412670170690432434248) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772246211) (lf 7969741119849947774998) (lf 15772246211) (lf 15772246211)) (lf 7986798647) (lf 1117010364392734806)) (node (node (lf 1333091880732508196) (lf 101165808132128) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121510330671253) (lf 855785095276511268) (lf 121510330671253) (lf 121510330671253)) (lf 3260711) (lf 8412670146501176623132))) (node (node (node (lf 1155211) (lf 1026915279751823404) (lf 1155211) (lf 1155211)) (node (lf 4094124061) (lf 7969876220142187741192) (lf 4094124061) (lf 4094124061)) (lf 53332689952801) (lf 3285391)) (node (node (lf 5570256915) (lf 1117010363385823286) (lf 5570256915) (lf 5570256915)) (node (lf 118210990497987) (lf 828744804740546580) (lf 118210990497987) (lf 118210990497987)) (lf 1941733) (lf 954857684640038923)) (node (node (lf 6375858207) (lf 8412670172889455689804) (lf 6375858207) (lf 6375858207)) (node (lf 121510062301381) (lf 8191327228716233981974) (lf 121510062301381) (lf 121510062301381)) (lf 2105565) (lf 85765799608348)) (node (node (lf 59926672416811) (lf 7674512142180183867400) (lf 59926672416811) (lf 59926672416811)) (node (lf 122060287959238) (lf 972878685722574886) (lf 122060287959238) (lf 122060287959238)) (lf 3408183) (lf 94564442800168)))) (node (node (node (node (lf 1597573) (lf 136347495383080) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 6493974564656153624584) (lf 4228259887) (lf 4228259887)) (node (lf 5973385289) (lf 7969876242132420296752) (lf 5973385289) (lf 5973385289)) (lf 3293511)) (node (node (lf 385035) (lf 8486457131592242069548) (lf 385035) (lf 385035)) (node (lf 1597507) (lf 828743704692031500) (lf 1597507) (lf 1597507)) (lf 15369543845) (lf 3441021)) (node (node (lf 5972959255) (lf 1035940071326974010) (lf 5972959255) (lf 5972959255)) (node (lf 12101460469257547055112) (lf 828753600833699860) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1958097) (lf 112155286781963)) (node (node (lf 10805821596) (lf 1053958868151566420) (lf 10805821596) (lf 10805821596)) (node (lf 14027448519) (lf 828753601639006240) (lf 14027448519) (lf 14027448519)) (lf 3178765) (lf 900805692213346332))) (node (node (node (lf 11074117765) (lf 1026937269984591912) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 7010510420318724866056) (lf 1450033) (lf 1450033)) (node (lf 14899970202) (lf 936857586492899398) (lf 14899970202) (lf 14899970202)) (lf 3391829)) (node (node (lf 1695903) (lf 116553870164022) (lf 1695903) (lf 1695903)) (node (lf 55531042086981) (lf 7674539165976971395084) (lf 55531042086981) (lf 55531042086981)) (lf 16711983305) (lf 85770967105564)) (node (node (lf 51129505521691) (lf 136347495694394) (lf 51129505521691) (lf 51129505521691)) (node (lf 7969930299079227113608) (lf 7674737328758622568468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1666396741098553426) (lf 1117002667811340360)) (node (node (lf 88858040197222780681601030) (lf 1117018059967332448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432137) (lf 7674728328156437577760) (lf 14027432137) (lf 14027432137)) (lf 3490073) (lf 7822320292945868685340))) (node (node (node (lf 4899086345) (lf 918828887084285996) (lf 4899086345) (lf 4899086345)) (node (lf 1396149973036613654) (lf 891813890416492552) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1826911) (lf 7674737355146901635140) (lf 1826911) (lf 1826911)) (lf 3506533)) (node (node (lf 11879456909) (lf 963882476215304246) (lf 11879456909) (lf 11879456909)) (node (lf 7822338331541218279556) (lf 7969786150348663422988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1941613) (lf 9060483112)) (node (node (lf 990878240020267148) (lf 963880277863219272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535388921869) (lf 891813891356016662) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161204) (lf 126450683084811)) (node (node (lf 1400875) (lf 7674476113383164837896) (lf 1400875) (lf 1400875)) (node (lf 120960574849172) (lf 7969885242734605287460) (lf 120960574849172) (lf 120960574849172)) (lf 3424553) (lf 1026906483659112476))) (node (node (node (lf 1155085) (lf 7527172396562072010796) (lf 1155085) (lf 1155085)) (node (lf 4228341815) (lf 7969885227341442498568) (lf 4228341815) (lf 4228341815)) (lf 12986944728738600517664) (lf 3359091)) (node (node (lf 117108525670533) (lf 136347495694390) (lf 117108525670533) (lf 117108525670533)) (node (lf 8486430125394151096454) (lf 7969669061156398088212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676909) (lf 1035922481355735084)) (node (node (lf 14966595743) (lf 963882476886474828) (lf 14966595743) (lf 14966595743)) (node (lf 8117504253868195217548) (lf 7305631313796454940698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 210014640652382) (lf 85768349745180)) (node (node (lf 90671650296583557193433100) (lf 5903633718300100444168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122060220711062) (lf 7969849215037097885734) (lf 122060220711062) (lf 122060220711062)) (lf 3359035) (lf 3892756520)))) (node (node (node (node (lf 106661890015364) (lf 109957605818408) (lf 106661890015364) (lf 106661890015364)) (node (lf 4228243495) (lf 7453205256490795139080) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 8191327243009885143088) (lf 8120967257) (lf 8120967257)) (lf 3162443)) (node (node (lf 1187979) (lf 8486466138791496826924) (lf 1187979) (lf 1187979)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 5972860937) (lf 116554675683386) (lf 5972860937) (lf 5972860937)) (node (lf 13490512069) (lf 6494019607249497178132) (lf 13490512069) (lf 13490512069)) (lf 1941713) (lf 125351036928011)) (node (node (lf 2885984291) (lf 9150611997831264501844) (lf 2885984291) (lf 2885984291)) (node (lf 16040714443) (lf 855785095008075808) (lf 16040714443) (lf 16040714443)) (lf 3293453) (lf 85768349859868))) (node (node (node (lf 13221798021) (lf 1035945568885194792) (lf 13221798021) (lf 13221798021)) (node (lf 3288670225) (lf 7674593206973476683784) (lf 3288670225) (lf 3288670225)) (node (lf 6510321749) (lf 999913478834339920) (lf 6510321749) (lf 6510321749)) (lf 3539285)) (node (node (lf 1140957193) (lf 126450682773558) (lf 1140957193) (lf 1140957193)) (node (lf 117111747289283) (lf 828750301761896460) (lf 117111747289283) (lf 117111747289283)) (lf 61030211084331) (lf 954848892238331932)) (node (node (lf 85837127663781805736280076) (lf 1117021358502264890) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 8781587009179482718228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 991351) (lf 1035940071326973963)) (node (node (lf 126455515504774) (lf 9150621013826612281444) (lf 126455515504774) (lf 126455515504774)) (node (lf 12470386349580669698066) (lf 8191327234213792120864) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 3277083) (lf 9150485866255372320796))) (node (node (node (lf 900799099506311300) (lf 1035922479140749356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2031801) (lf 1071957875511640072) (lf 2031801) (lf 2031801)) (node (lf 12913153249393488019486) (lf 7969930297422576746566) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424615)) (node (node (lf 14026940553) (lf 1117004865827602486) (lf 14026940553) (lf 14026940553)) (node (lf 1630279) (lf 972878683977744396) (lf 1630279) (lf 1630279)) (lf 7315693645) (lf 136348502523944)) (node (node (lf 2214846487) (lf 1117002666804510792) (lf 2214846487) (lf 2214846487)) (node (lf 51132458639373) (lf 7674701301061115166742) (lf 51132458639373) (lf 51132458639373)) (lf 141303956054201) (lf 136347495694347)) (node (node (lf 129204361732267) (lf 6051198663690790535176) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232775720983) (lf 828755801064947750) (lf 52232775720983) (lf 52232775720983)) (lf 3309867) (lf 8486529180390187106332))) (node (node (node (lf 81000834017446539126980612) (lf 8633977040986658373676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819218590) (lf 7969930263337716285448) (lf 12819218590) (lf 12819218590)) (lf 7181475939) (lf 3375481)) (node (node (lf 1237015) (lf 1117019159478976566) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 7305604288900155785236) (lf 1646665) (lf 1646665)) (lf 7449927759) (lf 3892756491)) (node (node (lf 12819095703) (lf 1035940071327137868) (lf 12819095703) (lf 12819095703)) (node (lf 8707854109071898083468) (lf 828755800259641370) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2105593) (lf 1116978477548240924)) (node (node (lf 90673421238059478307602444) (lf 7231799291609604079624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526426882133) (lf 7010555475006696325162) (lf 66526426882133) (lf 66526426882133)) (lf 3522875) (lf 6442893352))))) (node (node (node (node (node (lf 155659) (lf 109955995090984) (lf 155659) (lf 155659)) (node (lf 1062946280693907620) (lf 8781325793804024987656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882121) (lf 855785096081817648) (lf 66526426882121) (lf 66526426882121)) (lf 3473729)) (node (node (lf 95118293049477) (lf 8412634126500250615852) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819218590) (lf 5534689831825006821388) (lf 12819218590) (lf 12819218590)) (lf 59930162274341) (lf 3506553)) (node (node (lf 10604437638) (lf 1026930672914726970) (lf 10604437638) (lf 10604437638)) (node (lf 44535120453641) (lf 7305631310497920057364) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791) (lf 9060483126)) (node (node (lf 6509830175) (lf 9150611993433217990732) (lf 6509830175) (lf 6509830175)) (node (lf 5302214727) (lf 8781415875692177211418) (lf 5302214727) (lf 5302214727)) (lf 3350935) (lf 7822194192156302082076))) (node (node (node (lf 4630618117) (lf 954875276826345512) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 828752500516749320) (lf 16040468655) (lf 16040468655)) (node (lf 119311374647496) (lf 972881985465417790) (lf 119311374647496) (lf 119311374647496)) (lf 3457357)) (node (node (lf 1302667) (lf 8486529189186280128556) (lf 1302667) (lf 1302667)) (node (lf 13624729795) (lf 5903651734897633214476) (lf 13624729795) (lf 13624729795)) (lf 130857387475110) (lf 3539327)) (node (node (lf 1269787) (lf 117654187327546) (lf 1269787) (lf 1269787)) (node (lf 14564270277) (lf 882806691967041556) (lf 14564270277) (lf 14564270277)) (lf 1712305) (lf 136347495383051)) (node (node (lf 11611185285) (lf 8486529212276024311894) (lf 11611185285) (lf 11611185285)) (node (lf 53331750412361) (lf 972878685319921696) (lf 53331750412361) (lf 53331750412361)) (lf 3260687) (lf 954848888547131420))) (node (node (node (lf 581639) (lf 1035953265466703912) (lf 581639) (lf 581639)) (node (lf 1515685) (lf 7010555456314998652936) (lf 1515685) (lf 1515685)) (node (lf 6241755165) (lf 7969876249829001691198) (lf 6241755165) (lf 6241755165)) (lf 3440993)) (node (node (lf 3288473609) (lf 963880277192015926) (lf 3288473609) (lf 3288473609)) (node (lf 125908377215173) (lf 7010501415318493364236) (lf 125908377215173) (lf 125908377215173)) (lf 131407546245323) (lf 1116978477548142603)) (node (node (lf 88521223348365) (lf 9150503904843137646664) (lf 88521223348365) (lf 88521223348365)) (node (lf 15772262603) (lf 8191075027137100775446) (lf 15772262603) (lf 15772262603)) (lf 974935) (lf 1026937269984591883)) (node (node (lf 22542605918217) (lf 720652914045222924) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510599237829) (lf 828759099465662500) (lf 121510599237829) (lf 121510599237829)) (lf 3195173) (lf 9150503880653881835548))) (node (node (node (lf 221195) (lf 954857684640153644) (lf 221195) (lf 221195)) (node (lf 1414163272302936090) (lf 7305793433487435923464) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 53332690051105) (lf 3457387)) (node (node (lf 1812111379) (lf 117654187327542) (lf 1812111379) (lf 1812111379)) (node (lf 98531217785703672605851654) (lf 8191327223218675843084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906726117) (lf 94561892663307)) (node (node (lf 6375596059) (lf 9150639012831959007304) (lf 6375596059) (lf 6375596059)) (node (lf 114912724082829) (lf 7674737329858134196246) (lf 114912724082829) (lf 114912724082829)) (lf 761917) (lf 1117021359777448042)) (node (node (lf 1417261) (lf 7231790284410349322248) (lf 1417261) (lf 1417261)) (node (lf 122610110881943) (lf 891813892429758502) (lf 122610110881943) (lf 122610110881943)) (lf 3178801) (lf 94561892663336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036928040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 7674539163777948139528) (lf 1433647) (lf 1433647)) (node (lf 66526963769429) (lf 7231979457584931782704) (lf 66526963769429) (lf 66526963769429)) (lf 3195205)) (node (node (lf 7526974222789667537028) (lf 7896161321232462676012) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 175926021685280) (lf 6124985642184786214924) (lf 175926021685280) (lf 175926021685280)) (lf 107598678076771388835266596) (lf 3375485)) (node (node (lf 1543675913) (lf 963882476215304250) (lf 1543675913) (lf 1543675913)) (node (lf 48933166948361) (lf 6493992585651732906004) (lf 48933166948361) (lf 48933166948361)) (lf 1958125) (lf 136347495350283)) (node (node (lf 794657) (lf 9150548947436481200212) (lf 794657) (lf 794657)) (node (lf 7449731143) (lf 828752502127362080) (lf 7449731143) (lf 7449731143)) (lf 3383707) (lf 8486276978811053899804))) (node (node (node (lf 11074084997) (lf 1053954470104891432) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 7969732104954111623176) (lf 16040452263) (lf 16040452263)) (node (lf 14967087307) (lf 936856486981271620) (lf 14967087307) (lf 14967087307)) (lf 3260753)) (node (node (lf 1433735) (lf 9150638997438796218412) (lf 1433735) (lf 1433735)) (node (lf 46734412161093) (lf 7010456379322219577356) (lf 46734412161093) (lf 46734412161093)) (lf 1892553) (lf 109960223064075)) (node (node (lf 1286173) (lf 125351037239354) (lf 1286173) (lf 1286173)) (node (lf 119311039013001) (lf 7305793440084505690132) (lf 119311039013001) (lf 119311039013001)) (lf 974947) (lf 109960223260744)) (node (node (lf 30239321546787) (lf 9150639020528540401750) (lf 30239321546787) (lf 30239321546787)) (node (lf 12396576851988690042896) (lf 7969849211738563002400) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079) (lf 1053928081825677340))) (node (node (node (lf 1630343) (lf 1117021358502264872) (lf 1630343) (lf 1630343)) (node (lf 12349374612) (lf 8781442887394336833544) (lf 12349374612) (lf 12349374612)) (node (lf 14832804045) (lf 7969930293024530235454) (lf 14832804045) (lf 14832804045)) (lf 3391845)) (node (node (lf 5436219409) (lf 1053952271081603126) (lf 5436219409) (lf 5436219409)) (node (lf 125907840311429) (lf 7010528436916257636364) (lf 125907840311429) (lf 125907840311429)) (lf 130857723322538) (lf 112159246352424)) (node (node (lf 720662262378037388) (lf 8486457146985404858440) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634004080183119200394) (lf 7010528442413815775254) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7986667575) (lf 125353386082400)) (node (node (lf 1333088032240467976) (lf 909831586185822270) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 120960776315076) (lf 936849888569327652) (lf 120960776315076) (lf 120960776315076)) (lf 3309863) (lf 8486457122796149047324))) (node (node (node (lf 1269899) (lf 1035922479140782124) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 8191237149027105013768) (lf 499757) (lf 499757)) (lf 53332555800609) (lf 3309935)) (node (node (lf 1220629) (lf 125351037239350) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 7010438369321756573716) (lf 127008023060679) (lf 127008023060679)) (lf 1941709) (lf 94567060471852)) (node (node (lf 10805829787) (lf 8486457149184428113996) (lf 10805829787) (lf 10805829787)) (node (lf 114912724033677) (lf 6272613645666841002010) (lf 114912724033677) (lf 114912724033677)) (lf 1941725) (lf 900805692213231644)) (node (node (lf 24741897609229) (lf 7969660047360073564168) (lf 24741897609229) (lf 24741897609229)) (node (lf 122060287959190) (lf 999900283486847014) (lf 122060287959190) (lf 122060287959190)) (lf 3424567) (lf 1026915279751708712)))) (node (node (node (node (lf 1138823) (lf 918844280247222312) (lf 1138823) (lf 1138823)) (node (lf 7449485359) (lf 828750301493461000) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 7674737344151785357360) (lf 8120901717) (lf 8120901717)) (lf 3342663)) (node (node (lf 647179) (lf 8634031084182186917932) (lf 647179) (lf 647179)) (node (lf 4765294659) (lf 7010429357724455305228) (lf 4765294659) (lf 4765294659)) (lf 129757741613220) (lf 3473789)) (node (node (lf 5972877321) (lf 1053954470104891450) (lf 5972877321) (lf 5972877321)) (node (lf 12101460473106039078920) (lf 7305658332095684329492) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1958065) (lf 112159514787898)) (node (node (lf 10805821584) (lf 1117009263874277460) (lf 10805821584) (lf 10805821584)) (node (lf 14966989007) (lf 7969741125347505913888) (lf 14966989007) (lf 14966989007)) (lf 3195149) (lf 918820090991263772))) (node (node (node (lf 13221601413) (lf 1035944469373550632) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 7231871349203642138632) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060556288154) (lf 972886383511928902) (lf 122060556288154) (lf 122060556288154)) (lf 3424597)) (node (node (lf 1695919) (lf 117653516009526) (lf 1695919) (lf 1695919)) (node (lf 97926090784102505085681668) (lf 7969687071156861091852) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2040009) (lf 85765799510027)) (node (node (lf 15944730714125) (lf 1053967664244621370) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 7969885233938512265236) (lf 1663051) (lf 1663051)) (lf 991349) (lf 1117002668079775816)) (node (node (lf 88859811084653856798556166) (lf 1053968763756265568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027432081) (lf 7674737335355692335136) (lf 14027432081) (lf 14027432081)) (lf 3522841) (lf 7896107269240841109532))) (node (node (node (lf 4899282953) (lf 954857684640120876) (lf 4899282953) (lf 4899282953)) (node (lf 1396180759832092710) (lf 936849886690279432) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6510338135) (lf 7969885260326791331908) (lf 6510338135) (lf 6510338135)) (lf 3539301)) (node (node (lf 14026940557) (lf 112156629106742) (lf 14026940557) (lf 14026940557)) (node (lf 8412634141899923931268) (lf 855785093665898508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742821) (lf 6442778635)) (node (node (lf 990879889489035404) (lf 9150548940839411433544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 42336231399437) (lf 936849887629803542) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264583256) (lf 128649974775815)) (node (node (lf 58827831877675) (lf 5534689829625983565832) (lf 58827831877675) (lf 58827831877675)) (node (lf 990910679573102740) (lf 7969930278730879074340) (lf 990910679573102740) (lf 990910679573102740)) (lf 3457321) (lf 1035913683048071196))) (node (node (node (lf 42334217805837) (lf 7822320301741961707564) (lf 42334217805837) (lf 42334217805837)) (node (lf 516155) (lf 8191246156226359771144) (lf 516155) (lf 516155)) (lf 12986944728738332016672) (lf 3391859)) (node (node (lf 14295474325) (lf 1035953265466703926) (lf 14295474325) (lf 14295474325)) (node (lf 8486466154191170060422) (lf 8191029990041315360788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906480301) (lf 1035922479140667403)) (node (node (lf 10671579287) (lf 8486466156383682871372) (lf 10671579287) (lf 10671579287)) (node (lf 8707800064226900869260) (lf 7674566195271317061658) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 210014640652350) (lf 1026906483658653724)) (node (node (lf 90673421238059478307651620) (lf 6124994647185017716744) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 7674737338654227218470) (lf 1777753) (lf 1777753)) (lf 3391803) (lf 109955995058216)))) (node (node (node (node (lf 1089541) (lf 1026930672914726952) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 7674566185375712411656) (lf 7449468967) (lf 7449468967)) (node (lf 8120901705) (lf 8781623053369664536624) (lf 8120901705) (lf 8120901705)) (lf 3195211)) (node (node (lf 1187975) (lf 1026915279752134700) (lf 1187975) (lf 1187975)) (node (lf 5570617411) (lf 7674512144379207122956) (lf 5570617411) (lf 5570617411)) (lf 13208400238163494748198) (lf 3408255)) (node (node (lf 5972959241) (lf 1026937269984591930) (lf 5972959241) (lf 5972959241)) (node (lf 110514274869385) (lf 7010528441314304147476) (lf 110514274869385) (lf 110514274869385)) (lf 1941681) (lf 125353654517818)) (node (node (lf 2886000675) (lf 9150621005030519259220) (lf 2886000675) (lf 2886000675)) (node (lf 14966972615) (lf 882806692772347936) (lf 14966972615) (lf 14966972615)) (lf 3326221) (lf 1026906483658768412))) (node (node (node (lf 1105927) (lf 125351037239336) (lf 1105927) (lf 1105927)) (node (lf 11215841098488869093392) (lf 7969741112153366380552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321741) (lf 999917876880851032) (lf 6510321741) (lf 6510321741)) (lf 3277151)) (node (node (lf 2214731789) (lf 128649974464566) (lf 2214731789) (lf 2214731789)) (node (lf 125907840311491) (lf 7010483400919983849484) (lf 125907840311491) (lf 125907840311491)) (lf 61030076604459) (lf 963856091224653852)) (node (node (lf 88521223397525) (lf 7822338331533634011208) (lf 88521223397525) (lf 88521223397525)) (node (lf 13893214411) (lf 828750302432985110) (lf 13893214411) (lf 13893214411)) (lf 8121147495) (lf 1117004867103031372)) (node (node (lf 15436406918) (lf 9150639028225121796196) (lf 15436406918) (lf 15436406918)) (node (lf 51132995625029) (lf 828753601907441700) (lf 51132995625029) (lf 51132995625029)) (lf 3375389) (lf 7822338307344378200092))) (node (node (node (lf 900799099506311300) (lf 1053936877918666796) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638576050203) (lf 7231979435594699227144) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038159) (lf 8781587036667273412678) (lf 14967038159) (lf 14967038159)) (lf 3457383)) (node (node (lf 11879587985) (lf 116554675683382) (lf 11879587985) (lf 11879587985)) (node (lf 56629748359235) (lf 7453340366678639755276) (lf 56629748359235) (lf 56629748359235)) (lf 7315693613) (lf 136348770959400)) (node (node (lf 4228128799) (lf 8486529204579442917448) (lf 4228128799) (lf 4228128799)) (node (lf 100344827939109294114947140) (lf 7969849206241004863510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16711884985) (lf 1035953265466703883)) (node (node (lf 95669055742090) (lf 6124985639985762959368) (lf 95669055742090) (lf 95669055742090)) (node (lf 48934106488855) (lf 828759099599880230) (lf 48934106488855) (lf 48934106488855)) (lf 3326251) (lf 9150611967044938924060))) (node (node (node (lf 81000834017453136398098442) (lf 9150485875051465343020) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1564846) (lf 8191291192222633558024) (lf 1564846) (lf 1564846)) (lf 6778806339) (lf 3408249)) (node (node (lf 3691175955) (lf 1117021358502264886) (lf 3691175955) (lf 3691175955)) (node (lf 44535120453701) (lf 7674539170375017906196) (lf 44535120453701) (lf 44535120453701)) (lf 7449927727) (lf 109960223064118)) (node (node (lf 14966579351) (lf 1053954470105055308) (lf 14966579351) (lf 14966579351)) (node (lf 5436465227) (lf 7010528444612839030810) (lf 5436465227) (lf 5436465227)) (lf 3195139) (lf 774704901438930972)) (node (node (lf 97318390292645) (lf 7305586267904576503816) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973401685) (lf 7969786166841337839658) (lf 5973401685) (lf 5973401685)) (lf 3350935) (lf 125351036895272))))))
set_option maxRecDepth 524288 in
private def p22029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4e2b4860b051d1a460b3861c846308c4142468f805a3212346c0e1077117360b385cc8d17011466546838706342a33cc21d1a3119d622981948ce7013c68a467180ca345a02cc04100b1123629c848c891f14e424741b5808a06d203ec06500f9076e03481da8253019c09442e7808e0b9a03cc06500f10cee035833a85cb011c17242eb808e0baa174c04705d106e602281b8836f01140db41058086041219cc06b067101ee032807a80ff019403f43c58a760f121e1c53b07850cf6035833c8aab14dc2aa45598a6e15621e0c53b0781124629c8490891314e4244448b8a72122a337c04b19a9199e34186788cbb1a0c32e45ef8d0617ba2eac6830ba916ce34185b28ca31a0c328464b8d2619d2312c6930c49178634985e08b831a4c2e0461d8d163442306c68b0c39182e306860a8bfb18342fe45e58c1a17922e2c60d0b8916de30685b68c93192c324463b8c9618ea2e1c64b0b85197e33986668cb319cc32f46278ce6189a30dc6730c35194e33986528a6b1a7429a45ff8d3a1962271c5ff09c50ef62ff83bc8cdb17fc33846438bfe190a318c5ff0c611906320866e8c7f19b431f457f8d1a15fa307c68d0c1d171e34685c68ad31a642b446758d2215a2335c68f0ad118ce34b85688b0b1a542b445358cea14d2271c66b09c50ef631983bc801f1614007457f8afe003a64fc451196d322e0388c9e812301b4048434f80e60d3a0dfc04d037d070602681c083c301c40f041df80e2077a0f1c07103c50bd602782f480c70124031408f80da023a046c06d0119024e03680928217012c085405f8092017a096c06f02590bde02782f685f3013c17c42f3809e0bca2f1c2a7191506660188198838701340e141078096041a2eec6730bc516760ed85dd0c82167469180789a63012c0b88106834b07a40d24d2f82ea064a17dc04f05f533e627582088b7b33e42de46238bfe188a696c3b506e534ae03280c103e6009403c41bd809a06f2694c1710171349e116850c8b4f0124017805e8137169c04d405b8056012402d4d25805e321a64bc02f192d3456192805e894709e43c94109809604220dec4a30379168604d8d150b41348e0978190850314dc1404d218c22187e346861e8b2301c411180b88007010404d85a10d16164402c80031995347e12180b89a3b037c0c94915922e13ec48a4d1b809a089405c4d1982ca019c07482510b59345e010807c8b4b169404d4d158d1618a41d745a58b4a164c02c45ab8b56026a689c3cb085934462d0809a9997332c0db4d0f81ee0f5233bc6930cee14d23fac2770fe9343613c88b68bd3164c2f44d0b88da0ec2667c00f0136333c2bf4d098c8217720f2c07103c931fe2368c7e9a0f012c0bf83e70211185e2ff861699b3336404d45a38b46026a63fc38301360ec463f85a09a0b33d41494d0381aa091265fc537197d3406137823b052533fe1348cfd84ee0a3267dc69f0bef1a4c2fb4cf98cda176a636c049005a31b267bc6310bfe167a67ac6810c0933ce2aa8cf18ad219fc34986908baf19cc2eb4cef814202b466a4cbf8a7a15522facce70bea1a7465f46818d061a022d4c5a9013518d6349863499db0a3465eccbd0be933ae2a384570af133a60bc828699cf09ec1314ce5809605f408345d983b6026c66785d8992b00bc64a467b8092037419880628b9719ec2e545938cf6164a649c049005a324a02dc0d100b516b6021809b0b5a0412671c69d0be9338607081968b2f1a342cb4cdf8bce08fa63ac5790d3715a463a869a99bb31a43264cdb8d1a176266cc5a10d1616522c3c6170136161c2d54cd78b4a026a309c67b0c253356016805a99a701cc1c980b88b5b16b433d85a48b9b010c2e641bb809a06ea668c66d0b790c6618c82d68b731a342dc4ccf8d1a168a2e7c0a10489173607485818136168c2c085b9025116be2d7866d0b99160e2c185ce999b1a7c331c6930cc5332e2e7809b0b0616a2664c32900c1179e04d85e70d161682030c04900c1331e29e857718d6154a636c0d900b50a0629e8c6c84ff0a04059827e998b0b0c2f9c44f079d16362c685f29987108c2b04cc18882062c23a4cbf8c020a3a2c7c67d0b1e1a6c656c53d0af1329665285f48303060465682828b1719242c58609051d32f62c786009977180465cc58f0d3632d265bc423196132d62a4857899671144658c0f707a132be30085eb8d3a17aa656c0b708c532ae22585709953040c12c4ca788a613bc2b846798cf214d231bc6830c6d16d62c585b4994b1a7433e4ca381be09122c4c5890bde0962650c50f0ae1327e11581de993b13a4225834706e5326e23986810d06191a64cc54904f2095a64bc04901b6016a64ac04919270ccc0304c91814a02d40c9405d8092036402e40ab8156323e058801c991b15a432886830d29322e027839905e532262af842c990f0364642c04900b5066606c8049065201720cac19901420652641c0490662017a640c0490656017a63fc68b0c5131f61ca804f06320a8c17a4c7b8ad20a3434886930c0531e60d5801c98ef114c2b84c758d3a1a3a639c5370aaa122c638c67f0c9f1a4c3274c6f8ad2178c339869698db15542bb8c6b8cfa31a634e869a8aaf14dc2a1855698cf09d4632c26904c1070e11481c298c710041d48c62839b06cc0e645538a6e154a631c2e30625) (ReplayFast.packedGroup 6 0x2814056809f032e38de0898bbc968f10945118e37140a012c056809f032e047c5a34e398e0e1d4c0d986d49c6f288c2128117140b013c0258049150628141ef8a769447012c212804f07e61d2c71b80ad013e01240c78197144538de0258425009e0fcc3a58e37015a027c025818f032e2d1a71bc04b084a013c1f9874b015a027c0cb818f022e2ef271ac0b1015a38ce027804b07e2118a5abca59022a27e2212c42516ad2bb62d78aed13c6012c0248b01821a27e2576c04b0b5e012450b45af8b5e044c08c8aec8b5f2c040878b3e820b06e42d7810496af38bc2af8b569c6302c404f83b9187a32aa5abc0b1013e2d5c1dc844b1a2d38be0568e2d813e065a715c113175130f6058809f09de0ee233ac09f01620ee433a8d16884b02c4056842508c6157c1968c3c9c5309e465a8e27851a389630586a69c47063c3974e218226046457941ff83fe091270fc44d0ae12d56027804b00922d5452a811317412f1e0e481c7178d387627a81a9092d2d5e025804916ae295c0898ba49c370ccc031468b84261a2a70cccaf051d385e1f481089c2b0a5c18082e49c17066c10f81b6805700ac7054cc980623322709c0ab05e90e861d082f49c2302d405281968a1b0294051850c9c1f010c0b585a89c1b112c19f8d6c9c17034402f45df83b6177c33685009c13063c703c7630ab1381633f864f091137f626e8dfc9c0700b40304e01856637fe23e84889bfb0ac424445e5887a17926fdc34706f537e60ee84ce9bef13dc04582089beb137c13781a3047607f261cc2791b6530ce6198a5d060630e26f9ca3317ca0c0c5f34df189f6127236dc5370832110436d4def834612426f6c4e500e601c4269463b8c760f026f5c45306f137a627c8576886f01cc03784369bb301b403884f51bb1379e036806f08a203dc0aa4bc98a861552569c1ef03d22b4a563cac703d62f226f2c47d0915378e2c28de18d0215626efc07300de112421c4ca98a9e32a26eec65f0bf1376e3198653091137660d4820a95f309646eb85548d371a6c2bb4abf957e2be26e7c5431bb12afe6e78b03026e2afa5b8c5f70bd916262c486a095f32be45b84dd984b2154c6ebc58d0d113756039806f0871374e09c81311569199e33386a09ba314dc36d4af995f204e45574dcf826204cc54b4dcd844a07026e5c0370121372641a8827056220626e3c4db09f6192c34f8dbc867b0e1c14e82eb1a420cf26a8c2a31aa10e2e1c5829d09360baa6e2c49b05d1370e22584349b8311ac2388a7e9b7f05e40964dbd8a8a15da6ddc0df02ea02e26dcc3a105f136de11181ff03bd36d663885549b6709bc1474dab809636aa6d8c47d091d36be1aa8353153136b65508117150d36ae02783f29637084c10b8b1a9b5313a42674da7842206740f481da9b4b02dc0e04d9f87d236060bb81089af70e7c17c4c6b8732367a57bcaf515ee0f945784765887a35e4239475f84f6155c63585788eab114c04581568e7b31a42ba46f783662f8a362c2710f4d1a961dd83f9078518de2ff864c8bcb0eec2f245fb8c921a922f2c3f919d60f0c31b86a084cf35ec2f286f70b86019413386c500ce04f40c587548bcb17ec2f246f784ce1b1422087548bcb35ec6c04267889a099c3b286f70eaa17946ce46f7889a099c3b2857d0ae2135427884ed0e7a1bdc3af865f04de14e43194d8584d236126d1c57d1b4313942b84d9f854e0bd216dc4f10ae10b4e169801505b536762be85709b37035c0484d99806e0da415282d49b2f03c41e2426784ce1c8e33f8cbe8cd3135c334426784ce159439142678bee019c0348d970ace099a6cbc5371af6192a6cac6350c9e122429983c086c3110c15a83609b2713b42b84d918a2a1332391c0670bee1c8a6c7c44b0a7a0d1c21984cd09f211542ba4d8d8c66197c2624d8b8cfe15626c4c2cb092d04ee0c4813a9b0f115421a4d8584ee09926c1c44b068e10ca6c0c0670e4701a4133c2670e4535fe307862a9afb19fc2a94d7b84d21c8a6bcc6450c8e18d434083c30a62154a68fc4411af533c61208d1e8ec733d4147473d89aa35e236dccf10aa519a6035806919d1179626a806b00ca01a42b3843f0e7a13dc27484f30dee1d8c3af847d098a19a42f281fb03461b6a6bdc06700ca09c40c6813c9af301ac03484ed09ca1d7c3b18ce988fa1312115c22b19d135de03680d3017135d6225843886370a8c18d82f29ae700dc0474d718b2e18426b7c02b011d35b622f84329ad705dc0964d6989ee0dea6b3c0db190300c46404d6582ee041a6b1c44907a135860b7813f0259357e061802706b601f2288c5110ae135760b881969ab70cbc0314d5980da05526abc4510ae135560a381949aa70cc40314d51863a0bd26a7c3830c3935360bf81069a9714942b84d4989d2134a6a3ccaf0519351607481289a53012c694419181660642290c5290a4215c26a1c0b707713506278820a9a7f10846624d3d88e20eb269dc29705c9141628280b89a730f640844d37888615a2688cd111a2d34d61ad807a990703746414d3386560182691c55f04b934661ca83b89a2f148c28e85709a2b028c05082829a23035c0a68371011d1676063821100d207ac010859c9a170e8466ac2a305e9332e3058568996f0a8c18e82d88d3b13a42b84699991a123a34bc49505b11a5606b836f0121)) (q (ReplayFast.packedGroup 6 0x39c11f82fd0092295c51d8a5888ef11f426b848a836f08fc07381b7083611dc32385b3024917260268049147e344c51b45a9889e17220dbc2fd047e06dc1188a3b0b51179e2e4844f1a2d17260088c7701f516a611f81b70a4e039c11885a90b92106420687488b9301340248a3f149a071436845a985fa02c404f83b9089e148c61e8570836f039c1188049036e1a5c53e41b78092039c53f82fd0462344c535842d052e00a41e481b7012e292c2bfc51f1a95025e0258049140205740268a3d03360714065809701fd06de024806500ce2754507818b02861aa207fc213007e16a42c180ff0369025e0268049147a084c0258a01007e025c1708387036e29ec2e4857f01d210c4507423f81ce0bf4118804b047e179c689842d079228241818a691a2e044c5b14a69846210b41e48d131a2e29067178bb4941308c421683c91412013c5208a439c5e2eda520c231147710b4518c3c91a2d282668b804f0096044c5b345e781ce179c1848a090ab21a1c324847708e610ec68b8a30947311ec2444a318096044c5b54a098bce0c2411f8a0901ce08c4026824d0dba1b3e36781c703962fec2938be08d9f2f045eb81c90a4e2f2a2f3c41b01ce08c4027804d18ba2fe42938c1903921b7402785e718b91a5e20c840114461d3211fc0e705fa08c4058809f009e08fc59a83b90d2e0fdc20c840d0e921aae22783d08d2f01340278b17166a149c59081c90dba179e2ac86870c9211cc21d8d16847f039c17e804d009600fc00c801106060c2450e8af316322cc459d8697078e1b3c16b8a31162606b40f384f70ae214942898e2f16462cf458480c70392084c11f838f02ba1aac2f34a31809a2c640e3804b04621b742ac86870c92388423b46cf809a2c6411882cb092a2c4c0e386dd0d9e156421f8c9a8d2f0c2417e8303143a2cc40268b1904621a5c58981c70da128762918e309413039c17e80b1013e013c5048b2b16520ee41818b27141b0db468b4a0981ce282450680e705fa02c404f804f146230dc61d8303077230f450e8c309463013c07382fd0162027c184830f186a30ac512c3b9187a28761b685230ae1283617e8231009e10b41e58675140d282617e82310096106c5aa8303141210b41e58b531417044c5cf4a0996b2044c5d34a07986a1d961818c2e8d2f006400886968da31b743b286d0874f0e9c5ba813715850e9e09c81311565039e07383a706220bf411880b1015a10ac2318c6081cf0e9c186831101ce0bf4118804f0096281c7178e431a262d840898bb2940f0e9c18880e7015a027c0258a07032e27da503c11902262bda4fbc04f00962d0c0878b068d7714f42ba45b9868e13321d3c41b009e039c02480ad013e0e9c1d5c19714350e9e02480e7009e012c4ff823114ea0bf421583d9085a0e9c1d483ab074a16e408689e88b73013c0248a7507960f242dc818b01ee1aea2dcc049009e012c4ff8183009a28e453b84ef06e615c42898a790862087c2dc8a0c93b313dc045837c8c470bf471e40e7860e0c1417e8231016202b402480e708c610ac54140e787560ea41d3830714d2144c29280e713b202b404f804d0096012401f8a4113ee290c5188431042e28ec035829d0672188c2d5815d032e284a4ecc9f3086227624f9c04f00960fd24ecc3d9015a027c0248197031e289450e829d0716348419c458184ee32b2073c2fd07560e9c18382ff14d215b42898231016202b404f804d0096012421a846307b238d40738a3713fa29c4505821f032e16e2073c3d9015a027c0258049007e10b41e5819714de281c10f89d913ea275c4f980e70262019c0ad858093b329bc02485b9141204344ec45b9815e02b4024803f00ce03a40b186790b4616e4094828503162862503c04b0092281c4f8810d144929be026804b009227dc4ef810d142529a617f8307060a0e9c1d482fd046201245d58a6d1c9601245378231089210ac1ec8a69087215c4212c0b100321092534c049009a28dc2188a69053a0ce43108613071632845384e4b80920bfc183830514da0bf42164e47853a0ce271ec23108592eae00c801105fa38f416a8bab195538f617e8bab1b8b11242b84bab80320044277849305ad2db6056809f032e2bb2212c4ef09ca0d3a118c0ad013e01242128b6d0abe08c45d581971b8a0c1c17f8a5307962bb26e2c55f16a92eae17e804f009200640088bab1c8e29525d5c2fd00920064008830705fe38f452946af9c8a2952118c4b7015a027c0cb8b6d0abe1094027804d0096012401f86af1c461bfc5d08b95142e2cfc1c08251019204040818b9d04622eac10f85871b89392621e84749bdf137c6f74e47860e0c3425882d91855279e02789e7060e0c3459749e7809e01244f482ff13cd2bb6025804915d903fe08080ff199d3916183830d185538f625882d89c6f0064008849305b12db671a80ad013e065c7228e3d009638dc5b64e459c7a012471a8a8298c3013c0248a83060e3182721c04f00960c1c5b48e4182262ee271fc3bb078138f625b8a049c77013c0268049060a0c4451c472b9c760fe4206872a9c771cbc1fd874a972f07140e38a4c8bd317a411f4a0594462d1a212ca05084a38d25a6c04d0096012451f8b4d02262e5a5a3cb470e96106c3954b47880a10243974a23809e012c1f84a05884a2d1c0258b6d1446) (q (ReplayFast.packedGroup 6 0xb84029412180ca084c06085aa812f014c17e804f009a0f1c04b830d02422f9c58b855b17ed048611f8121078e014c17e84250a1e013c2bf855b160d15fe058809f0a460ee40568c770325143e1e382fd009e19d45d04425847e0bf41e3805303062d54027804b0ab6044c578423f812e0c341e3804b009e2d9c0898a428243025c18683c7009e109428781210336147411f450f809e147459a4425812e0c3407f804f0a3a281a090c097061a0f1c027851f0a3a305c212804f009604845b344bf83e601f2212c0af015a027c02780110a3a139427784f10a1e10940f0809118b6317c60284bf15c9025e1e380ff0afe025a25fc4bf0b39025e027804b16c238bc08980968aff013c07f83c71856014c59782fd0ab50f1e183830301fe014c17e804b0afe0f1c2d481130ab62d8a2d4c55b148115fe17e804f0096281c5a986751415156e2af8a3a878f287459840ff80a603fc170c55f05fa10ac006845513e50b7e24a81ac84a71bd439087610e1606de0eb8c6681ff03fc68b8053009e01240db83cb13c62ca41838b2a836f0bf407f80531c6e15c42ad842c81ff0bf400c801100a60f1c22582d480a703fc029800d08aa36ac17e80b1013e0ee41b681b7168e013c02489ef166e0c0c59941b780a615bc17e80ff0162027c1dc856d0b5103fe029800d08aa36ac02782e1036e03fc16f86230d2e15fc62e8bb908da094a2bfc2fd009e012c395830f062231545b383cd07ba1d0216fc45501fe36ac17e804905be1cac184830507b60c043a083cd14d50b7e22a8dab009a012c354830717f62dac12683e317ae071c36940ff815a027c0a4819280a7003422a8dab009a012c024857f1a2e0b840db805301fe0e3416f8a4d14fa280c51f80cf04260f8c358824d1c1e28bc2c1819b038a06d412886cf14c90b7e22a8dab0d6503fe027804908aa36ac0258a7314ea27fc23485c880a711546d5804f0096014c34b80ff06222d9c60b83dd0d8103fe027804b16d238bc720405385c211546d5804d00960e34184830717f62dac60d824d02d60f8c06381c917ae1ac4029819b0d160b7c07f46cf815e02b414246c183921b4a359c2fd168d06de02781b70d662cdc1888b348d670c241838b3a836f013c02481b713d10b8602782e10d660c241838c3a8d6730dc1888c348d5311546d5804b0092288453e8a0308da0f8c3a5462388aa36ac027804b0092286c53a8dc113fe17261ee874a8b670754633438b8b1e32fa170c04f0092295452c830514ad0a860e2868a847f09345e9412182262eda073cba5060e2e8204bcbb3060e2ed2006c0e70542039c118875b0c461d4c11f83f70a7e154c34385b507161acc00682fd009a0124360842d0792048409285c905fe025c68b8a3c812f0bfc17082df0092126c2d980290d52145404b8a7e8d53066c0ae80491502149c52780cb038a03fa04bc0490a2a145c04b8a4a8b9308c43ad87530a7e154c33e8c6905fa1aa42e446c181ce08c43ad86230ea608fc1fb853f0aa619f4634838b009a012451986a9893615d2311c23f0462003417e8d1301ce00341c5823f054201243118a5305fe295c254874f056628c43a1462381ce003411f82a107ee08c417e842d0792188c2e4804909521d3c36a824d1456068c0e286ef149213c46a54623847e08c400680e707160a8417f82fd085a0f240248e2f01ee345c3608189143d179e0e38bce847f0e2c073800d016202b411f83070612288c231804d0d9e30fa11fc0b1015a012411f8e331505161e2a9873d0cf90e2e07382310eb6013c02680490bce161c3a184130c4629d45fc8c57061a3174293838b1831161e2c3800d01ce013c0248e2f1436062407b86c08bcf039c006804f00921aa41d286d107961a5c11f85e68da30e94118875b009e01243a184130da2179c34b46d185fa344a367c24d0d9e1b52354c0e7001a08c43ad86a9141a1b4211fc0e7046208fa368c2fd009e01340248c3517ee29cc68982528d530bf400c801105aa0f2c354840714461d2a354c2fd0162027c1dc801900220b541e58697009e01242f3ca75186e094e12682530bcd1a5e027804d17f238ec5fb45e797aa0c445e9400d801a013c024858713d10036006858781ce0a821c5c1c90da90a8602b86d484a7071c36a400d84620a84073800d047f107c3ad400d87b201244f7804d13be012c4eb89c305fa00fc359875b071627b44f383810b0e094c11f89f1001a126428b89e1009201344ef86d50972071424a89dc801b1acc0064253815a027c02480cd04a5161e025804913ae02b404f815d04a7065c4ed400d8092094c02689df0096275c4e1803f00190a8602482fd04622d1c21589ee84a7012402689df043e084c4f8851713c108fe24d821f001b335c30982eb001a0a8414f85ad04a6154c29a867c836f27bc18289ec81cf0124073823f0462179c0db89ed13de0e2e17e80b1013e0ee4024804d13be012c4eb804f13d200fc216842b089e0f6471783d513b60d941b7815d13d627440358387017e149c28a89e113e22c6c2c3838a836f179c118823f01ce0bf40278049036e29cc51d8a748bcf08c41fb8696836f106c0db45b385fa01242d98a7d0a2a2a122d9c231009210b41e48d170d5106de2d980e7047e06dc17e80490bce1aa61268a2c8bcf02c404f83b9187a148c2f345b38462) (ReplayFast.packedGroup 6 0xbda60fc53d18c12f6e155801095d3307c57481f317b523b62a3854911d9343e71285769a0b13bc1618d2c99d30af41ea4c6189ae068c6304a7788fa135c53b458f8a7a163a518ca310915333e6758de10d412f5e1378bd6999b135c6304ccb88420f4265dc03d035932e62f08602995b137c26b88ae994333dc1d64c5f8342317c2ac4c9b819e085c66f4c7189be135c44b4c618aa6317e6388de498b709bc6658db298a70ad4159894098a309e41464c3d813618fc22e4c3b847620ca61bc42307a130ce675828908e930c62298c2f89de3672615cc8d1bfd306e06c8156983306cc24e488b81ee055a443c8871115287629c8a1c9293106c202894892ab10541ff8954980b02942314bfb8836254a5fcc0b50771073611d81cc8c7b09bc0c7863d0ad12fde01b815497af08ec7144bd587360d3a5e9c67d0aa92f3e0c7829291b7236c27084d910bd236e46d84db10a92ee65dc84d909b622125dcc97f09c2228a4eec45309e602244ee49f7882210544ae49d984760a32203c8df082623221e3c0ef03060f1a1cbc397067e0dca1fdc3fb13b227dc5dc43fb880e2f3c1fd4407931a265c203894a979f0ff4209895487f725741fd89a49773263c2008952976f11446874bb588a210ac07b83d69767102c20f89549763027c00e4bab975631442388bb0975711ac2348bac96eb2ebc627846d18a52db60378d5896d7065c0a94b6982a20554069819696cf15042a188e696c70b2c152834e96c32d8426c84db11192d8645784e113152d4e2768d9c968f389c2bb4b4588460f3a5a1c4570806161a59ec18302a12cee325860305252cde22b8cc08f8b110421f87c4966b041c1fa4b3384f233aa598c42307d92cbe2278089059a0df2595c3a908e52ca61558a7e964f31c42a94b23854a2c8601d82d68ccb19942604b1b8a6e378a58ccb190f8e10fc3ed4b19888e11044c04b1781960a82589c27915e611bc2328af799760a3a579c2790aae282433e846719712b96572843f08821f0a578c4470ee92b964bd84470fa92b4e224803d00720f52566c27918f52b1e11d8c7a958713ec2608ccd1b792a0627c82350a5529fe26b8db51bfd195626f864a8c7718ec32a4a7b807a0b622bac4fb0a8a15d253cc2b51b2929de0d18c7294e3110c319463d8c1634020c8c0df032209122dbc63d0b6e0492537c4130aad29a629f8554930b1304456488789ae221a260c48109f61302445c98509be13744454985915213844c2488789b613644434a4f892e12cc16a4a4d801a1bfa3dfca4d149e1efc21f87ca949f1104223896a949b110c21e84450f8129260c68692948709e41474a41846a081a51ec4d909ae25ea51dc4d909ae261a51bc0d7011d28c66388558945b36546c54a2b824e10d2512c393069d288e26e8010943f313c62682ff188d287623e84d7143732342454a0f80e60f3c506c2a50039282e0c48a088e6b003439a4a0984f2279a399c00d0e65281e6828552940b135c6744a01874a1c824ffc54904f215da4fec52f0aa527864f086a08ccb14f4359866493f3071424e49f7880610644a449f39a2e0df24f8c0cf0b4127b605981968b1f163c2a949eb84ee24e24f4c03d06f9279e3b1855693c31a0465f49df82de02e24eec2cf06f91c8e325872293b3103420783f912ad275e27d893093ab33ec2bb49d3883a38223afc5490ebd270e2748d8e8ec30364031474f95a62b1a3a5c0df1ab91d0e1fb8a04897f009425f474189ae380239ec44b1bf51cae0618d348d0705d42314339819a1a0a090c37f0671008e01181208e43114c4ec470b89d637e237ac17102111bbe26b8db08dab09e465a46a5887a1a92339c0db0ce519c605e86708da3139c26646cf8452077a101c4c906d6080c36786d101211b4e1a782a507a91b4600a81e1016e0d3a367c0a303c11b161d1822d01711b061cf83e506351ace34085548d6310841e746a98c9e174a34bc2690d891a2e15a82b3102d19d60688d6e8c4705ec09645878a7a161a19cc29906a60ce21d0c4a10741183e06c8e1a8b9313a41a284cc8b53037c0cb42b786160d6c01380c307020a5c2d48e150c22184c307862d056e10441d645a986160d6c01380c307fe101415b8d7f0759167603380e902c6333a2bfc3ff080a102c4cb455b81b6386a118c06300c20294029c01505e5006626e8488802314fc23d8e050aa90036058809f00960bf40068053003208c4008830906060c1c5b28a2516d5143e08c8b448023012c02480ef14060c0400889fc884b183419c43c788a6055a1d5c64308b90dc622483d48543066c1504019803208c669183aa81ff01940358acc80330034087823080231acc17e8019002203fc1b84231801a04441e340ff809e012c1f986ab08aa08c407f840d08261d6a1e3c049001a04347178a20875700340778b6c80a738bc02943719ac60b52029c00d00a60dc407789f686e3003408c805285c309dc1c5423f86e2345a090c139017e01ea07fc74308321d22029c00d0092013c02589ff015a027c08683aa801b014c07f823f001a0bf4058809f0772157c2ad8097885a00fe22783d4801b08fc04b80ff001a013c026804b009200fc00889e314aa28cc4fc8a53071a05ac1f182970a2a149c6198a4509360bac30b81211a22274a11fc09701fe013c024823f14aa294c17f8a56847f)))) (q (q (ReplayFast.packedGroup 6 0x94e12984a90d2a27dc2ba45f98e9e2ff456781f31785130604e80a716d5094e226808309da17e4129849513e5094e2fc83370ab219fc33185f709521a5422684ed1a2e125c4ee8a0d0e661ba426082528bf31a54226808309da17e412582470ae2055413f8513086210b461f45f989da0cdc2ac86890c1612a424b88db0076055c0c186650bf2331a34ac4a90d2928360398a0c8d2b113427685710a261b441a384ed089a15c428984cf00e21b442ac8af501061a540ef80af1027204c63c469598d60754276849711b60aac01d8c8b049e0554093843119120fb434a8a4f95ce2ba42b98bd1182207cc57048db89da236c52741e983d22ffc56a81ef179507a656481e903e62b42564cac903d62f12573cbd915ce07cc60e4c1384f209dc4284bfb84ee098a5d8c6d10a2a0de2122c09d01520912585c223044e133a57ac44d1c412b0e01880609497301c56b81f31799280e696840683a708ec0e945cf8166173a4f7c11316b11cae013872a9203240448e49d9814602dc1dc852a930b2404482841312392406207890091b70a9424b40ab81562c2c4f7811315e9143e41981b3132502ae055850f140502ae086810f1441020e0558bb7010523162928dfa880f101c20c88c48e2709bc5fd470b89f20a0232fc26f13b1143627c84ce83db151c630408383da379405584ed0cbe14341fb83fb092e00d40f1870b089a13b42b880ab0952144c29280828e1701b45d88090810709fc0df823300da020c3858e0d18d60fb422a84610aea1cd405c450d8cbe07b46f280ab095213b424b806d00ea06842868c788983136c260470b889a304a1cfc39f05e9197e6f280ab09da125c01a8e2b068e0244051844d09da15c40ef8513099d1436374800d191e08ec28645f986e636cc719437384d209dc14741ed9bca02ac25484ed092e113468b85710a2614944098265002a024468a80d303da24542268cbf0aea19fc22a85f71b1e10d419b81270cca0a045d584070e260a261348ce683db00540488d1503d909961a1837283db113400a81a1005601d404880a1014a034c60b812703da2d846e082651b1e0cdc63582890bf21c2c7008c488bf315241348ce70bf217f42fb85dd0cbe1a9c3018579051e236c620898491b7259c52589ba851323fc56188fc84cb118c21882a907ca091c6fd41ed8a7a32fc144867f0d1211542fb860b1b1e0cdc332828103da159c14784670e26339c13288f303ae2162332c27904ee236c45f8665117936665328baf02262d7a620c1d703f5204e1a686d083db14dc620826f1b32378c4ec84db03da09944094c418a6e38cc1348ce704ca378c25e885e982f0544126842d1bf5304e68b8372949711b4525828b188a298c1818c4a9497292c6098303182d039e0738a16987f309c61f8573188137960558e1c825704ac21a48c5918a232420788d099fb209442283a9106102ae25480aa921337e4596450d84de24242ac850c921309bc33f86890bc2182c0fe84db19fa24226e5c277116136661378d991b820a3430186010bc217dc63481fd1b6a136c3858ce711fd366613785530cfe1a242f0860b03fa0a3462884db04ee22fa67dc93508ae24b2437c4e103f914364ae896712a62594485843d0a761432055c0ab03ce33ec01b806d059621ba67dcd99092a33ea631c2a31c252f1e0c78d008feb09e43fa4a279bca289c5e38bbe976710745d94bfb847607d2480c4191201143613b8dc6815702ac01b850d01aa0244276852518ed1436055803700da14346cc836910df372c04f8e368d2b19fc34285f70c363614431886f10d621a463188648a1b38c424a80ab006e01b427686e90a1a0afc00e450d8d2a372c286852b0ada2fea71bc2c100391a5601b86949c6b02d417a4e3390de13ec4384e31815638ae27686d11c4f134c28381de9a43348448a4de59c4e3792055c1a90155323e00686cc96c7105c20e894a815700dc03680ab19f636641528c8f16c538862768d4a9ab310fc6ac4dab9b562da25adca5b1c562d6a6acc3a908f133ee7108bfb9c12050c21c49f788aa363a48ac9f717f6265a2c3c27704d215e467d8264851332fc2c3838b0d0e09dc32489150e2610fc239828908e915d665f838b0cfa09dc13c8c69117e15d445e471393ae24ca144c53d071609dc1448dd1122a0ea426c89088e1724f427d893a815700dc6ac86d10e160a9405587129c4f072c0e28a32941f09d413489e68e273664040803700da1c4c5074e0581ee093a389c00d0e6a1cbc3898d6f84ee09a44e94a0f88a202e4507812b079636ac21a4d5989da35bc6ac822d03c935be2588d6f09d6144c28b85711c0a0804710c14d1c1309741274e0583520832700c92512320abc4854deb811637aa4eac27704d227541324d0d84ee34326dac9ff1b6a151447e4db593fe36d42bb4df99bf22d7a6fdcc27181a0a2c5d34c6584ee31926fcc10f14c9252620889489bcb2f7c5e38a449bc3052c2b84dc184f236d613b88c09b6317bc35048ed8a7a23b26d5c17502a135a62298d689b1f11342194d8b889a36726bfc1b3193135be27581a91ab3145c10349e1908a06cc4dc46bb93c21aea69ac279198d34b613c82809a43105c20f887692a3105c20f89509a270fc46a683ec9a2311f46fe46e9801a1ba2262c1d5098931862a289ac898b0cdc26242f78546) (ReplayFast.packedGroup 6 0x5c417385a91525057e0248d1b0b222a3c0af8a9085cf2a941c7819901b2320454c829705ce0b94309862d074a05c430780cf15ea2a841d88b3908d2064c5518431085e05520ccc3d903321bd4543419987b203641ef83e315422a8c0cc83331a5e2d5c21342e7860e0c1417f89d11542066454c421b8436177a0afc6bd064a2a6c6b38a9901b601a410f804509360e3c14b8d311516339454b806305fa0cc4173815f153d390e2b98aa298b3126c14b838f05d506960ce81a487430c741d04b638102055a53eca7d14da0c1c62c4a7d85fe0c0c53e4915922a107c5b14e41882e10744c84e3d84f209dc45d48bd84f209dc45e4e3b974e285c08b8b3e9c7311ec24f4aeb822e047408f8aea825711340954b399c722ce41ab8a9e9c730d6c1a98a9c9c6f0e042388305076138ce00a82f49c630e4430e4e2d875e18ac30f833a9c57058c66881289c4333dc1d74e13972a2d2c0898a329c0313843254dff84ee09e445c4df9831e06243ba4de59baa02e23e4c0dd12a11ede6f287c9082a1eda6f2c40907fe1ed26e5c2791b9507ee27081fa994b09c413487a28e8b137443a46c384de09c43c146bd81b6018a0a7c557194a319a00bc06d00de377c00b814f0d7a111422087448d7b1af421e86c29a830b1c3584cf980da01c46a042d58ad2006e3058372802f377c00b806d0036004c07d844d05a92c3e036807119f107be0f781eb161d378e27b8c7696772e740898b508507043c59240a98152029c1414afd888209b40c68b3a874f0e9c57e4dd787960b620afc61702bd36762788d9c9b6b1364223864a8f4f36d43d4843d0f4d36d6220844512392c9e59389ec9b671f4421e87da9b2f10fc22387a89b1303540474d0f84ee343c1b94d75856a27b26b4c49f04aa356e2c686609a7b0ef40074d2d86de35ca690c47b1bb5341606f820c9857135c6154cef8a861d8a676c4eb099d30662a68c18948309a413a8c67051a07545204ccf81020832658c26918f5326e0d18476991b0f942f14c8b9aea188e31184328ccb09ac33248db9b2a35f2165c44f05960f3a1d1c3a311b5322613d85431892375c65f4c61855e110c26e8a2c989306cc12b4c418e82104c5934c3f80760f3a5b9c27b04c12d5e22883d4960f140c2664059817a01620afc15f019a16aa1cac39505f12b06633827519d90f5e22783d6956314ec222864a827304e409b8131158104e6558813916e52bf657e8a9a960b005402f4afb95f604cc5824afd960e04cc57e49ef96ae047c4f74c2982be163a60ec17f02112aae03480671555305e1c281f319352eae06e8d5a8faf063c3eb4b7597562dd260ac79d0eea06cc3eb4229845206ea5b4ccef020d0e665b4817102a10bee1cc82a705f530361828d3c88e70e441c284729807139c267425b8086011412d4bff8ad6081a2f4c3471ae9031e06385e900b12f662018cce978b11146cb46678cce15e22dbc5b70789290e1388a4286fb113c1be4bc38cb21a8a5d8c34d08652db6136864a96d714dc22382711bc52c2e01e8a0c8b1315242c48cb4960326fc26e898a95eb033c1d745a580821692574c38107be3852573c071045202e2571c387053a0b92570c44908692b762a3858919d52b567128372949f10fc325475b9852126c61143c389960d3a072c0eb01ca0f0a3a9cc8d00311cbe519849b14a91c1e383875b001a12dc39747078e0e09e452787530a7e155433e85eb0e0e38e412b4ad184ea095a564c6351c7d293e00684af0e5d094e27282529407022c6b449f3889e34124f6c4d71bfd12fe2798d888183030425f473d89d21cf22e6c449079d0dde03385cc86eb0ddc2b783748cab14e432a49e388e617ec2bc49dd824e03dc0a84951805a017a480c1a109211d8e3b1855491b7089c6dd44c180de01b4260437b80da01cc1bd481387e20e7c1f741e9889a07a20f6c53d03d907a66c784391ada05ec05c408383d2020c27681a9041a149470f474f84f2274a39ac52106f11cce05189ec880f2f8c0e38a5087f7082c106824103c907a625481e885ab0b540a941e983d20fdc2268cb103d224540f4844d010632fc33f86890bee182c1fd840703060dcc4c2440782a6049c690841712a224040eb8d8487f732fc33e8c6907f60fdc2038a030daa13e422a86d118d60fb234ac507161614aa332c1d703ed16be2d78a171602278a2bac4e108862b1a0f4c1e9089a020c07b815502ae05bc716844d01ee0f5407b8b6d0a1b0b4471b43c785820f52129c503099d07a6254844d010613b40f489f304a50b56037801c84a7020c12982d5078e07a422684ed0a1a078c21685710a4a15d4126826f02aa055c09381830cca38041b986030bee2fea332c665180514362768496878f226443f83c7055e22320f4c4ed0106113412982d505560f1c24a81e30ae2149421681e8878f21cc44c88a5115e22b413b853b087a09a42a284fb0aee1a7c35386350c96182c1e28b61078e0dca16ac2530e6a1134276857109520b5424b85131c5601cc40942d5889a020c276850d05aa0d1c34a42d58e660b541528e2a8e6738842768571035600ec715824f02aa144c2188c8904fe293a286c7f3115a21cc4308d7f0bda16342fb86a718ce36d40ea850c8dd31ba44cb843f12e51ba621e844313011a562768bb08ccb30540f58ae28aeb300460681eb15b9)) (q (ReplayFast.packedGroup 6 0x125c39e8035040202324c7c26f04d21e02480c27304da21ca345c68b1056372434582af103d1a2e3458dc88cf3034c0494673831e2412307cc491ab630622efc033146d172e06985c78066023a2dcc56f0a1a125a148c27518ce32f414845a789d216e22c1c1df03c608b42e4457f881e374228bc5170afe28540e38b928aff072c0e28a128a2f2e3450881c91715141601780608957113c61744a5831233ba217c5070a0900fe166803e87bf0624147860b088e15a21edc1891c0d0e862bf83a1082e10744c643a18afe26941cdc57f0822263a1a0ca83150a15cc53242f594fa0c3453a42e789ca1332150c9ef1c7508be27a8496844f13e4601422384f2197a109c2ab1201083e093845515c107fe2558082837b09bc32a41b5868e3522046c08d0146035c64e81e0833736cc2228441132d05fe27b8dea82f30e0c0b6861c8013032c004415f8ada055a090c3671b360054512405f819a353a003c34109d21332001c003000e274454a8d231b59000e0018106803f12846dc400b844607fa004c21719ad001e00f8a8b000e2a1c0bc8008800f001c33d8a9e800f007c5458003000e2a4c06d81b500be066c0058aa515460e6c0af405f803e2a2c54e8121041e2a6a005c0071526359c54c817f00be002c19283e90ce60a9c55081bd061620741738a8e8017001c5498d671532036c00f8a8b0016018a0cdc39d044e066a107c0071526036c11741b9806234ca0bfc01f151611b4238820f1545001e00f8a8b19ca001a0bccd231529041615183a0812b13ac106405f80060422029c16118fd002e54d82fd06662a840828338800f0a2c54b4003800e274400182fd0bbd001e00185cb153e0f7c54d80b5061a2a646a884a107b62a92001c5cb153e000c1c18aa302fe05d45438a8b085e172c54f800306fe2a741c18aa307be2a6c0038aa106463232003c5cb153e000c1c18aa302fe2a1c0ba81151515000e2e58a9f094a0bd428b8a8b000627440038a9702fa2a1c00585cb153e12941ef8a9b03722a3c0ac80a1022a2a8419185a70d7a2a341508a92800f172c54f84a505ea000c4e8800b0a2e2a2c0dc8a8f008a056410e8007150e05fc63f8aa2800f06e454785cb153e129410e83df1536001c1ec80530011002e2e58a9f094a0f7c54d81b9151e02d40358067012a2a7454482a702ee05e40bd8a87152e2a8c00383d907ba0bcc1918aa08007145c545800300ce2a240bb805e800706e454783db154a000c109800a80070f6c55285cb153e129417a81b9151e056400181c90015145e2e58a9f094a0bd40dc8a8f02b2007c0b7817313a22a2454b8067043a000c0e483db1526145c55244a5819203342c142f589320f7c54d84a513a20c941ef8a9b016a028458282f4894b12641ef8a9b0b962a7c0dc8a8f008a056405a85c7094a0bd463582a3153a01ac6d785a08b8f06e4547821d0b8d129625283df06422a6a1efc5cb153e06e4547804502b20f7c543817d02ee05fc0b88a9715122a8c545821d00ce033430789d1060e31fa307c60f0bbd185617f8d3a8c1f172c54f83df150e05dc544806702b206e4547804502e22a2c066817d152e08740bf8aa305fa31fa1efc60f1516044c4e883df1542028470d460f8b962a7c1c081b9151e007c0b7817502e627445448aa3152e03241f1867887bf172c54f838103722a3c1ef81151516007c0b7817313a22a2454b80c90cf1172e2e589d10662177e05080628b8f171c54b45cb87b6145455245c782e605f402f8a8a8b3b09a456045839516007c4e8405f82262a1a029c0b501420c8c029805e894b2a846d6811f02e22a2a1edc3db02262a1c0be8a9702fe390a1edca8b02e62a5c0ba8e4285330f8c17441b9816606ea0d2c0df1a5106661bf8299067504161c0862d0c262ba470a8a8707b20f6c60e8aa2803f041454d8199154a002c00f81a4820b0c943b0400b8a2e2a4a004c1151541001e0b4804304a2001c66b85ad0b96002c0dc4007800e0024082442f82262742173c02f151a071435e8a92845f0c9403141bd864a12946d282f4836b004c039809d153a017c1988a9f064a048454d419b8092036c05c4121836a0334023837f00d6066c54981bd024218b466b816102ba2a8c5438e37041f341c550419b83362a8c6b38daf153203341bf855b15423034316861315c62ba41ec8c1d150d066e6b38daf019a0dfc23683ad0c5a184c57183db0ab62a82090c61315c60f64090815d02b6066a090c1bd008e01ac1bf80cd0b46187c30e86290242033471b8aa0824333240908a98837b083c1098217151e06f455241b585fe2a6401882fd00c106966988a8683372a1c6c08a88803f08bc547821301b2011c3078c8115422a6414b8d25190e018c546801f0662066c0e28a9f0702033c574859d0c22185454485c70b0606d41288a97034a08ac548422f83322a9410fc22f0379066627c82e7150e06642178a928333359c54c838f0332183c5508e150c2a160c06c8c9700c62a3410f8225095e070210fca8f043e126c0cd81b904a22a5c2c8c1730b5110be06c8c8501b2320454c8199071e012400a802f151a10bc547860f00c62a8417e83311c2a2a7c3088613019e336c31683af07620d4459c8469154605d41cd8bd515ce12ec6d38a90885f071462c849b0c2a160c70542e781b20b9c6a98a9e85cf) (q (ReplayFast.packedGroup 6 0x11545008262941b2bdc10785f49403049c570437781960dda4fac5391bb5261626f863c92af10ec6d048db8f7a10743dc47b38f66111c22089408f671ee421f87b290c7218c1aa835315b1218e616835b15b51b4e13a818f1c3232a204ac45107aa1d341b481571c22065c36980df01291b16134826f10c50e666b2839881ab07cc3f4409381aa024a006c00d0d8907a600681e88b7300342dc442f801a10ba3a9c00d19a51d360068b0a8e9300346f243a3801a0e8a3a2c00d14191d0e0068c788a1b00342864731801a36ea386c00d19e11c1e0068d768173003405c401d801a0072382c2710e03062414943df84e20f7a31dc4df0e8914c6222843d0f71032622182b5019214bc298863b00311bfe53c8d7c8df70aac50084788def261448546dd95e612e227bc4f70116082a366c54319e51ab62d385130669162e0068bb10039145e15282d6871f33a44ab433589d232aa120c4e50a5502be2c58478815b0034079801c813f0034045821d0482090c229875502aa0e3c1d9833f02fd013e50b8a5b08da295a026c53d088e33ca025c3ff1c7d00360578d2300190126305865e801b003435680ad013e013c02680490e0e065c0c7804b083a104436686dd0a2e147c29384b7066a1d241e68d4a80971c1c0c780ad013e065c356804b00921bda006c6ad001a02b404f804b0092065c71187430def28840558b4d0dba071c5c846dd849a02ba35ac4df18b51ab635686b50db91b36025804915d61afe4fa811113b51ad625b8c8e8d5b02bc2d6c55104b909461348722843b022c072c4f70419032626e88da8163137423d8752815f02bc056804b009202c471780c90dee1c02064ce2f0092012c06486b505420fdc2c78b8d04f21bea064c04b009238bc15080c901621b3421440c9809238bc02582a10e0e063c50b843d07ee1ad457680ef1af211e40648b3f02d60f645aa838d009a384c05780ad050a2a2410e82510d5a15642d6867f0c6a039235ace2f009601240268e130d9a02bc0568707031e2cfc386828504a22a22058c0ad013e065c37f86cd016202b4025804905422bb45aa842101ee1c1c0c78b3f0d6a1d341f1846316b51ad60258707031e2cfc02482a107ee2d540268e130d7e34cc2a986870c921c1435a83e319811afe08182510d7e09c44f346ff9c5e003437f80af015a012c02486f7850a09e454446cd815e02b425b8285149a12b413c800d009a1cc437b86cc949b12dc52641cb839628fa5fbc03b17ed34ce2a085430e0934be135826d0f2133de71384cc9613313424d8bf4958b0d5433849df93be04dc0998b0893bf000c0988ac4871f01bc4ef42e9871e0ba21bfc5390a76267203ec37f06aa0eb467b807c9a5b09e413886929a530e141d84af1887e2bc20edc19f0432076a692c28314a133ce29b8cf287870e741e14d1b8c2a35c46af46c580e21b12348c0670d2133d64a2896f0566260a4f8c38513e107be0f7800285730ae41324ce987b22ecc202895c99cb062468749579766255c20d89a499b7336c4c384e11155336e26f84dd111932b665688ab09b626fa65ec47b1bf9285650a828e996f09d46a38d7e96e3339c5b88d7e985714e461545f584ea17d21cfc2a3073d1a0626e8680995f09dc6434c9783120a3a645c9e5022e2bba643c28f18ff33d465f4c6f83ba1342630c1d504a5317601e8495196d2bde13c8af6894709dc2514a498882292262cc6491981315e48884410f49315649a84410f6131260c68a42986b06341b94c299322135c4ca4a91952215622fdc5fb0da930660c781890f5130360938ce697f72c945ce810d16a12f560c781890fb12e4e0c787b8971b09dc2c746238c4610e25c5c27b196929e626e8a78890315142404299871a0a621a1c3431915199626d8664967705d40cb4af5870a2bd21c3c3871c8d2ce61a981988c2b0e0430a4b2b89ee32aa583c44f19d1016601080588867112421945cb828e172a582c32f0f912bce2728b06955701945554ae981ae34b21fdc4f107f529f62b38af294e709a45fd42658896099234ac4e50d290e5e225839694cf0a8c1ea49fd81a635ca1b4c037054a0da416b44cb845a132c0f042f585ea29f41848305060229aa17ac2f513fa0c3c1858a7293fb31541888a6685eb0bd462b46af8d5e30d218cc2a30631236e21f82b5081e236a340c5370b0a3744328852f1bf9191e20c851b0c8a191c327868113fa37f2573ccf513dd28962118a2493c7115c4f14ac189e2355a552c27519512a8e2f782569543115c54745fb8bf633022a7c54f05c611ec0d9849e953f15346244a9d88ae09ec63a4a9b88a21ac2547c18d151d2a6604184b8952f063c2088e4894f3110c53c47238a6e1c8a54ac60b18a12a4e23d8c18952333d41b94a8f8daa38945214a8d8826318217ac2f518b92a2e56981ac95132cec5284481890237c2543c161185107a60f4834b01722a16230812a950709cc03b844718de07f24a6c5390a7625324c6c1a91c1125562598082929325244aa894b081226322ecc0690bb129d601d8dd6946f10ec6174a2587a20f3c01d82d70546344a50accaf04ad284e13d8872875f0e041d74a118a5e37a4267412380860104091401b84ee2c6c2ac858f0d12119c00d49ef883a15624e8c27719d5146e21f8b2a8a23146c2884201868e322a046c1b509e6) (ReplayFast.packedGroup 6 0xa42a18ccd12b21b3400b80eb014e0d0c01f40eb8aae1a24305867d0bd6150c13a8a0f15a20a340e28df8814f365c40481a310c900a600785430aa2154c33f864f08ee068470483fb00da00cc00e80290686023a014c4f10146090c0f28206801f15442a18ccd0342029c0f18b270aae19fc29b847d0cee0a6c12e82ab176e193c00783d901d6114c277837b015a00a43a0815101db0ed413240298aae19fc33186690a862c9c666802908fa135c37d86cd162603b448e40eb8a862c9c2ab867f0a6e11f433b829b0cfa135c07586ff077e076436640eb8aae19fc33186690a862c9c666802908fa135c37d86cd01da29340d18866801f150c59385570cfe14dc23e8677053619f42f5825b0cc619a4666802909ae154412e8429021614d45ac8c010d9a03ac0ce83bf001e040c1de40a78aa2150c66681a11c12097459382ab176e155c344860b0cfe198c2fb84f11aa6290467c83fb014e02b40a3814d02a215c413f88c508520bb415483370692281454281d50e1a081a69ec441163524de4b8843f13291946328893683b309a4137886481db155c33e85eb0cfe17dc2a185370512053c0ec867704b603b469e4b0b961609d44e9889e9aa7135c6a94d5b90b629e442a4d53999a11f459381a1055611fa3c9c27104d21e4a694c27104de1dfa5b8c27513a5282e1388a0a8da709a436940958aa2025259dc26916e1032620780c893e3033c694439b883a0e6a2a0c541176d0d0e22583428e87038459d437f8a6e0dfa307c54d0c1d15fe21e857e89ef03a471544c5842e27c2148c26905210806225820080bf058402f44898e8602b223fc4f7098a280a156c2ad08fe12226a5c189031e1f52434c18f0f39214601d80fa8df709bc13488668ca309a42b385651266352c0648d95031e1bec48b45419bce143229ac9590a822c9c1558bb708fa154c33e85eb10a214dc13782690ca221a41dd85349a9f09bc13488708f1309bc138840b0f1122de13782710f0915062a0854304d222da6a5c2691245351e13882690f5d34ee13882690f4934ce0c48a4285e30bc400e4d239c7a137c60940a785660ac44864017813a029c0cb80168427084c5db43bf8a6e11f453f83bf0a6931c66f38c7085e30bc42534bd9960e00fa552c8e1087a23ba474c89f087a224a447c6cd11dd00fe07c803f00391f1655289328ca3219c552888e8b0b0aac1618585180a2b942a18a7f0f8a2f64223897e8b0b14dc2c28cf30ca214bc2a08543091223a2177c2ef1a2533c613482710f55296e2288a5a949b2934419843f104d33a616183d4995310746544cd391de11043cf4ccb91b2111c3cf4cab881623a254acb51022e294253eca9514f932a620b88de94b703dc66545298a52296c4bd4a7d94fa1f32647c27104de1da263cc27104de1e3a638cbb705920aec00e4c3f85de10846894c2d985a235c22188de985b10fc21e88d2966b2a1459a40ad815a093a428c26f04d22142602cc050882111c46b4b138ace2c4a578caf1105211043b84a95888a110c3e148f98aae2a54344485f91f2216c26b885e91f3136c26f88f8980b1e5c21f879c97b31f143ec499b98e2224c26d899a95b72b6c46984470f312b6e22284430f2d1f5e56d84450fad2ec60c68d00972319ac63486d504f211ac3494b8d858203e25adc8ef1ade22ea5aac7f50aed2d36134826f10d92cbe13f8e3d184d2c2e0eb814e88df11942378af6844b070c1124aed810a0de256ec0350072055a548ca9112fa110c4c94adb904e111c3b947d788861dc2112c1c1044a081a1fec40f07fa25d2231c1890fad0ede0c68d58872f0e5c23143b3876e0ecc05c4ad984de09c43c64a91887a10fc4b74a839ade24a2527c4dd149d29f6223896c94b7110c4c846238892188a526c43d088620a2515c0a1180927be1388db493cf00cc1fd49dd84de21aa07cc0f90039263e231817b08712566138898e92a738441a747b5831e25623d1cc3f07a11cde2708a828a6308ec67f4529887e10f44b64179842a05e21bbc27115610b3629883770f690af604382d682a3025448588d112c625740a887bd031a09a429c827b149217d426e84d7024e251c2f4896682a302544ae890b12c614e446887370a52254c22880f702a213744a383d5059a0af400e415181ee1144485826911a21e8c506818308ce054452686d48a5314e439b843d0f46137426b84df128e259c43f84531b420d1c0bf85190a52172410e8903834e00723d1c26904f615243358c7519c61154226875f9456339a1bbc5310882252a04ac0951b9632941bb8a5b0ebe1e8c0c48c868f471ee4643846b07151d7e65285590ebe1e8a1bbc91506ed1bde26e872286ef025437b8ca51b961e8c504818906ed1e8e6528a0b0f451bde458879515220634464412b869a133204aca5b0dee04ac04a475f940219f2095c12b0ce70fdc659412b88a2155c548867f030617dc4ee8a72812b372c52d86f708a22414339841d13de279c2c78a7d0d0e1b1422a864909e203dc23c83d51b1e04ac1d28745165e025237bca5b1b961bdc134812f122a0dde2ab875f1a6a2a446e7867f0d120e442fb860b16e629cc67f821106ed1bde6e586f7120a163c5ec84551206113421a842d1aca0fba52dc8b11ade2322526c1270d3e17dc6734a0184f631a46718a01196928860818adc9403))))) (q (q (q (ReplayFast.packedGroup 6 0x1a82372c6e509ba137c440463b8c76250c270887a8dcb224c270896c8d6309dc13c88b48d5f1be40eb87288ce72a54613466984f23012331c3031741161600e85830b09194629c8a1a85db0bb450b45b989ca33da2d1c34d0c4516162ab801c8aff26ec22b89ae86870d0c2258dd50039155e1a28d488a7f267c20889b886970d2c6b64205840a083427581e4815b240c056451f8a3e387a29acd2516a1122669789010f61120624a84b888ff113468b440b8a72102a23bc07710dd0a0e2dc8282883b32cc169441788a2114c169427384e61c8a205c1a30e6d0ef61de8744881308a410f8c0287b70f6c519438f807a0b5a1bdc38f17660dea201cbed022e2d2a1fdc253180612e21edcbe7060e2faa0e5c1cb172e28bc0e48bca83972f840e58bc087a300ec16c436d86da0b4a176c2ed17490f1e6058c09060629121e2c01501f50ef601d803d049d0bbe35782ef0eca295a1bdc41b08122692190ce030a0a093a177ce4505fe294a176c30d173d0b4670e81a910a2093a167c913088e1eaa165c8b5117222ec06488b2858f24dc221843d12fd0afe038806d04150a6e13489dc817333e43868ccf01710a4e24b82bf059e0072141c3c707aa0b4400e42658cbe227a115c96b080625a20cec443110906160158d67041903b621f890c80ff2a1c58b400f801e01fc076841d11e503b6076800f083a01fc2a185550d12182c5ea8a430fb103b6007841d082e01fc076899480ff01fc0078ca9033a003c20e841f00fe0fdc0c2822b05961e744648c0511ae09c426c82648457107c20584b3118d06160ce800f083a107c205807f07ee08ac477879d1192061426b827108760996679853f05de23c2115c41f08160fdc3cd88c70456111c66288d4845709c465584d70e450676007807f01da32a20c2c8ef11ce232426b8c3f0d622f6c478407f801e01fc20b841d00522472076c673001d01fe03f800f083e1074076802907ee06141658bb9120a0b1c6a08a9b08761b34138826f0f1506161fb8bb3058e1732076c551001e0fdc65985430aaa1a24305841d083e102c03f80ed030a21e414d88da830b34fc443818515b22b9444741858a86155433f8a7f05561ac421d81bd0d9a09c43c540ed801e0fdc44d8bb30f12136c2c285cc80ff003c03f80ed082e10743e5827102a7062413c8cee81db003c20e841f081601fc2a185370052155433f8153035212fc076894113de1ee20a9c5430aaa1a2430581531a661ee20a9c54302a6249c69f8a3d0d9a10ec5728b290d61054e13887a881db0b1c70e407f801e00a4007841d082e0fdc659891c8053150c2aa867d0bd609a413a8259022a33ba007c00f005222fc6b788f2805300a40078d4717aa2822014c00f0052353c17688f9047621c46b788a28053150c2a986890c1619fc31a85f7001e154412e802909ea37640ce81a9131a38742448a4101de0aac15f8923122e110c1e24029801e079c09785430aa61a24305867d18d2154412e826500520a4c26e828308a6022c17680ed0eb21d5c13c86d51a6a31445048391046a08e411e8183030a168c6fb81530b2e08ac03f8ad685db1d3c421429381da26ca141c97f01db063c50440298052099400785430aa61a24305867d0bd631a4076857f10861d643ab86d51a6a31445048391047208f40c287c5187903b6007899516e2248a014c00f1bce084c01480ed09ba25fc6b7891684cb003c2a185530d0e192433f856504d21944076c5430aa619fc327855104ba03b40144017833a005a109c0f717b103b61098e04801f1564344860b001e09940768283052608ec680870510d10a4e007826501da34a43bf8c1307b50a0e69487e509b60c82076c265001e154412e82830aa203b44aa885e81db15444aa801701da09bc60f8aa5163503b62ac867f0c9e1b9442d885708fa28c44f68d5b0e82068415584ef012a03b405642838aa21f9413784db1636255400b87fb087a1ff2132c55105da0a0c4c68e1d1bb20992141c4f10ab21a2430582ed001e154412e8195077a1e4c149837b16360c846698c5f05050ef60c4886886431ff469e876a85db15444aa800f0aa209742ac867f0c9e0bb4190837b8aca135c1a4c8ef1c7a274a190c321154a2c6c13488ba8643156433f86630c9e11f451889ed03420aac23f8c2d163609a445a8a7911650bb670281a108ee2d6a14dc1891871099601d801d058203ea0cecbb71bce0b04244400f941609942a8800f033a150c2a986890c160bb414d818f0a86154c344860b141e34043c042ed8a86154c344860b1bf230e43b442a98366120214dc2230f1506766ec81a9131a38745c6819c85072e3c11a81c5040e08a45ca4265801e154404184b3001d096e134826f0fcd067670489e701f503ae13883da801f003c07585430aa61a243058d4b19e238f414740eb801e03ac2a185530d12182c5a68b0b10da203c5e3892e81d7003c2a185510aa600a433f85f70d0e1924344860b01d606740d3825d049611342608399165e0074216832706420aa41fa84311b55090e0e48c06833b154412e8429165d03ae2788e091482247c49783fb152e050c0a68d86814f345c01fc7210e8a05fa014c55104ba114407b8bb707a209fc6648e3d14a20a0c6e740179c0a32ec5db400f8a86135c0078029199a2564366801701d61e9a00bc4d7001e) (ReplayFast.packedGroup 6 0x110c0584335810a0cd20cec8f3033a22420bdc48319ea0ad4297400d9b06169c0da85e9145605ec006422b87fa08aa21bc4f11b42144c266851707a9093e10d824f08a6003c2a884371bc6148428c8b0f0b9202b221bc21b049e003c2a8834582fe0d1403980ac849f093c10d800f085f114c1ebc5231b41093e2a8821b001e13a4229848304ba130412783b3035902b612e80ac8767114c04489e8849f093c0798584812f025c1eb439789e2387a19ec44d086d0b4622980f719d10ae626f88be84e71e24663421b801e01346f6821b076a013400784e905723274162801c8437003c02683470906154436e4085868e112c6ea84e91c1a10e46c1817b04360de40428749085e31ba10dc4e90a3231bc1d9415b8f1227fa095c34709d234fc16184330bd205ec1cb404d809a003c2758029034204ac29e8741197e19fc33e85f718d2056c6398a1103aa34ec13089030679056e2b2812b0e82274c0ad41af831a321a0adc12b0e821f0425288d6826b38846af404d805206840958135116e013419e8c050cd232fc589868900922212026c12b0099054e22d8cc0826b1dc457887eb035e09ca095c135001e00a40d084dd197e19fc3278491055604aa09ac4dd005206843df833d0a7a13742aa867f0c9e124415a8696825737b42d18370809b22dc26f821b02a61e12014c00f009a00a41178ae5045e00a46788722809b00a4095822f1c7a159409a8c87031a21a4026883e826b00a41178b5a825700a4117879f17921a24305867f0bee13543cf851b14821eaa075c4210b9900a60148d3b005209c4134800f094632fc140867f0d0a1a1c27c864f0c4a186c32480eb0d2e1ea44ac84eb04e209a435c815b02563292075c565056a2a340088ca5095e1eb2014c76b01d616e42a185550cfe1a242fb860b162609e4014828f026a0b422dcc797197e1a243a087a681d71dac2dc8cbf0e461a24305878d04f20a3c65f86890c1619fc2fb84d5045e03ac520874e8f1b1e5c4598c3511ad1dae37b8447087e30142a185550cfe1a242fb860b0053003c01484eb14821ea2014c55100511a060ea8c648b7316e434087f90a861554344860b0cfe17dc3b88723148604d467388088d0316e43fc85430aaa08bc26a87ef0d12182c33f85f7148220222dcc6f70fae111c3b58543122e1db22c5c4190d01151e4bd84e1113d14be158894e8a3716e43c6446f8a8e2a7200dc2690035014e06680528893159c2374437886e162a164c54713c504ae22485a302560b241ea433d8a5e33ca0adc4dd197a10fc20c851b07520ac4688845706be0cf418940eb8aca056c07547ef835e1fba03ec0c300f920ae2928dc48f03036c106475f89ea0832171cd0d1b960b8c45e4655984630941838a5085a3235c1448910845f15444aa85510caa3764117850d05a1195632a855112a919562a88029059f32fc33e8c691386003a014c82b0051086e26e84df10a906be26e84df0fd5056e44384dd09be219442a8b7319120754129888881d732fc33e853d15b2086c6798887126e013442d84e111b1013613d81ae80531954014843b12b232fc026867f0cfa1a241c585f70c16115410d80eb15b6197c3af815a81d701341c58455197e19f413f895904ba2f340d18ae11ad62d441678a010efe321c08a80ea859f2194223878084370b3c53e8a01199500a601489590e4500a6691853d12b200a465f86890c16003c49b8943035f32fc33e85eb0cfe17dc140838b072214f425d8c8916e6095c0ea81af04a6086c27089829287197c42d493792261384436465595e2256429e8cbf19e619fc3f7865509ba1faa415c00f009a0a041c584f908aa300c25981df014602cc05b812d086a0ee42b68694809b256460984a30e8213840264405880a2cda3f7c7ef09c220aa203c4071799245e5008bd29207365c62b490184762ff247cc271149107de13781f71972197a479c43f087a220205cc4f1017117d613485f491cf28ec58048db8a862be2463c2dd1a25231613482710ed90aee6ef85cd0576358a45fc1a30ca10b4612e82d0913707540a740b1856a02c2449c18d0be9223e4da818d0fbd21c6274834719ed21be3f0844713111a6629c869890d324bc0c687aa8e6f1cdc4df485f831e09a405746ef913225cc03b87d0827304e457d8002891f123c377847b138110464ce841113691ff61b88d63064e10aa3f3c27104d21ec22dec1ef161904ae2678071025600722d1c5a301f114be2978650893b11ec24e415b8f021114433412984ea373a074c15b01d204a42de81da8fb710f449747d9888624723d3c60b192d00a62b180290f4d1f1626e85688f87137426f88848f7b063c057402989ba137c432802910a91e9e2a9867f1ba2195426e80eb0f091e960c4818f0fb51e7629c8d208f37234469687bc86fb13bc1da82c306f916ce1b98d0f0c0613e42fb85b318051e2e134864b0ad2180c2fe8a408f1313e42d3476584d224f23abc757023e04544fd47579432045c5a042bb857603e21e2c3cb0789013602687408ea709c43f146ff84de1bfa2dcc4e10f8513463a984d087a331ac2dc43c5878a0f423a7c1890f491d0613c827711651cde49c81d711551c1650f8705188a0c14621470586020c2c6254663942e198c5cf46ff84d221ca2c1c9a109f6267a2abc5830aad1bee2a485771546)) (q (ReplayFast.packedGroup 6 0x3b2166c1750b510aee275820d010e0cf2113c43b0afa36740cd8ca703390876450843d112907c6451843d112d07b6433843d10d5066e3df81ed059e066a0f6ca370f7d020663f8530807f00fc49d40778ada15ac0408d0516c500fe42682cd00ee1f8401f88ad03460ffa01fc03f0c060dcc0c789b8807f0b340d080770fc207b44de803f0a7209a432589b907fa10f4168899e807f13744c48453043a027c29080f3007d07b603b89550fc101de03b82bb115901de0f8860118d2180c2f0812f03da21bc4c482cd109a09dc13481a30476138403b89bd16da07e429681d503ae15dc11389c083db07b40f8cc35137107b63008c69072e26f429c81f1115a09dc1a289b908aa23e40f684d7066a27021cbc1f1115a0b340d084bf068a12cc4cf89b908aa259461a840d18b218220f8c2cd0342213413b82690a62068c30189bd0bee12fc4cf8ab103e20982166c269059a1f841cb88ad109a08ec29886030bc211dc4c486650d5a27021cbc2cd0fc20aee13b82691372063461a84410c06180430485f718d219241a284550af215ec23a852d09f20fdc47c826103aa12f44e083fb057614fa1a2c9b9068a049c21a8dc30ada0e5a1a2cc350c0617dc53942cd92aa26e420e8277137a0b3426e84d713122704229869d05a2267c21380ef0bca0d12213c4530d3a26e43aa818306f20d1604289ac859b26f420e84f1137209a41a289c108fa109c4cf80f716ae0aac24786990cae0ff430582cd0ea9109e4de8269087a28721a2c9bd0a7226e413b8269068a267c21e818f0d250d164de89b904ee09a407b8b5705560d144c482d185a212e220ec84d04ee22b4298823b0c06180432785e10bee31a433289c109ca0bec4aa89bd09be122a1cbc41d072e09a449d441d84ee24ea1cbc4f11b8a267c4c4841d072e1f8220ec53b1372063452484d909ba27044de88fd0a9216cc49d43ff92aa26f21ebcd1d138d0ece6e0824f1c790ebe13c87f68007000c2de43a78a92095c6d88cb486f32b544e8435d835208ba123c1b304f209fc5f1424198fe31420dcca1310c100be13b88148047008c017825c8047016c0c18ad7017e06e45d58cc9184a30841ad8c9317f62c94011859f0c62090403185050142036c525835c84830c8c1188c228373309c08d8115164a2da45a8402f80b6090412380dd005e309c08d8b250372380a017cc9304823324610824701ba309402d802f01b6292c0c180a115ae2fec1aec1091c2e0f6468d8c22848f0904642802d164a046c70d8c26805f00bc64280dd0a0a090402d8c9503730c940dc8c2715ae309461082b7184509062af82408207091c0818241896e0902123c247096e380a123c24d095a37e40fb8d4d037e091c25b8df90a4e2dd41bc805706b90de651a81891829091e17a811f048e28d40e28a4686bb06243dc410382060d3608d811f13c90bd66088bf503922992120c0631c0602840838241021a0454596424195de046c5af41ad87d2042a0cbc26f158d00d601a800e82bf01b40398378806b120c2a8824f095e097407b8451002e38140d384368017078c00580350a062a6201ac00b010609040f184e5035a00e401a81df1b6e028c05985850a56065c0af424183c613942298241035a0f5c1d942418016020a05bc7c30a8d002e05b82f50afa002c0ef81e30a0e090205bc2f50afa077c0f180b709ca31dc1dc42f58146077a07ac201118204bc17a80f510c10d1629c843f094a1a642b4869f0bfa0bee3408a1085eb1e842178344859b060c1b9426b939619e44e441fd8a7629c20dac53909c2193c2f0864b1bde0d740fe40f5900a09dc32f86030bee31940eb88ff03aa201413b865f0c0231a430185f7047609ac226871104c606d409388dd086a10e42708455069a15e400e852d01ea32c422188e484fb1aac69f895d108a380c02b8cb3032a1e9412e8a16848f045408d811f16922c445b48a2884630bfc1d7420b84f223620fbc7571b31072e0ee820a827308ec0fb40ab84ba12b412380aa8207299408c8b2c815709742af80ab0492358a055c10304ba14bc0558c310a460b4c213847f05ea0bec6bd8d8e8157040c12480ab00c6037406c823100b62b0c050812d014609f412e855f0272128c38240ab8492109c0ca810b0155040e0818249059a042c13f8dcb04ba157c0e542cd89e216e20e5c1cb1211040e297825d02060b34618855f08390b36124810304ba0b34085855f1586065405542cd849209742af8d628397322c08e811113f5040e12e855f0a5e09742be82cd1862148c5db81bf0216040c4a4851f0395040e40c87f710361a2c08183ff16c90b36297824907a6253413f8dcb0d8606fc0ca8949059a0e9c5e88bf5188e2ebc0e28d4b090e31ea2e6c44b185d146e0ab851b02a9148e701844d0a4516e602d878100c5168e050812c8b0b028c6a1452f89620972291c05b1836018a055c0ab15d61edc0c486be874f20743fb88070da6206a1c6c189172509165f3838d17dd067e022819e8433091403886df0e521be410c8277120108663578766833f067c10c85d8827304e41d382ff13be2ddc4ef8dd315fd146e0b785a88a2f09c43be44a58a72293a162c9a1087a26ea0f7c845087a20ea001c00303de07cc58e41ed83da15e207ac45101ea2fdc5ab4089858a022439e43fd937210fc4c440b18a72) (q (ReplayFast.packedGroup 6 0x2f9c5f780a717d611a45f6816702d62de46cf8b4a800302245ca80df01b20274565802717de01f404c800100be2f9c0298be880fb02ec0538beb003e009c5f78383013a2b2c0448b950182027c5f2845d07b201f437a8b4a818318fc31783b08113027456580a717d6009c5f78383003e02ec050818308da041c5a5809f17ca043458a8e13022a02245f6407d804e2fbc05283d907c60f7403e8be6813f0d6c650872a813b028408380d301a2384a044c3291c05009e04480271466036c68a8bdf172a0a2c5f1402780a2022401380a10212384a044c027014a1a0a002c0a30009009e04f80d9172a009c5f383e507d603045f64027813a2f940688acb004e029c5f5835b07b21854308861f0b2e022204fc09d17ca029c5f58a33013e2f9c07083e717da0adc0768aca81c302745f280a717d628cc04f8be7014a02840518e130e0e2b2c1ad80f2813f0f941f58402813b029c5f5809d070a0e040cd8bf0813b345405280a3013a2f8c0768acb013e2e5406c873117be08540708bed033a05940b48b791aca2d2a0ceca330042019400f80bb0b4a289c08e80ff84962c52070cbe3013a0294051809f172a1cc45ef821501da2b2c06c8a330042010403283d9003e02ec1f283e717ce2d2c0b485ab0b4a185c5138ae30e9a2fa204fc09f146603846648bec81c3028408a80e081db03440698a33172a027e076809e8113034456580d901122e52079c0a5014e2fac05d82310c5a184c34183d90c29022605d807b070e0222076c3e702262d2a063c495144d00f605080a3014a029c5f58bef08da2e543838acb01b228cc01080df17be11a45f6801f01da2fa407f835106b603cc5f28bf1054a085c01e80c7144e1254193838e807b2fac1ad8be517be079c0f98bbf007a0b7a07fc0ed17d2028405180a5014e2fac2368b950e0e2b2c03280d91466010406f8bdf003e03fc0f381eb17ba132c5f8845b098903fe05080a3014a029c5f5846d172a1c1c56580d914660e0c00f80bb1c4219c2076c0a717d611b45ca80df17be028405180a50e0e2b2c06c8a3307060a741aa80ed158a10942ca40ed814e2fac1aa801f0176028c0f381eb17ba078425d8e2c80a7036451980df17be014c0538beb0706007c05d80f3075a18ac2cb867103ce07ac07640f381be2f7c03280a717d60e0c05d80a501420d441ad80f317ca2f741528211069e12ec07f8d091c1e038207fcda70e9a2efa079c35106b60f0c1528be480a72fc40798bdf01be2e54023801f014e2fac02983390c5a13fc00f80a10c260ba414c83d902122d2a029cb9500ca029c5f5801f00a503ce0328047014e2fac1c1801f0176028410b89f10c5218740b580e1820e2d2a000c0a717d62fbc1c1801f0176029403280011696010c0b5861d0b5618a432183ad06b62f9422e83d907ba01f618d8bec8003029c5f58bef070602ec05280a3013a00045ca80d9034a28cc5ef804100fa1a446b28b7880fb007c0538beb017618a41d689f106b62fc40828be480bf28cc0108bdf014e2fac00f80a300fa00160f381eb03be2f72000c065014e2fac5f78383003e028c07983d901c2183402f80410002001451980db17be03fc5f4835500fa0cec0f381eb097607845ee40ff808228cc19285e281c3007c0538beb0176029431483ad06b60d545f28be90636178c5f6831f01c103ce5f7816100ca029c5f58383017630f400f804114660c9439640c1822a2d2a044c0f317d1007e0538beb003e2fb41888a3301b22e542388d151bfe2f8a00fc19d05fa029c5f580a503ae041400f84a117ca0fa41f2808918d62d2c5f780db01a203645f4886301fe010c5ef8acb172a03042ca860d00be2ce410884bb1a4e2f720ebcbf103ae2fbc5f880a101460a1c2b98be283af029c5f58385033a0bf405d80a501421b0464683e517ca2fa4179830d00d60d4c00a8a3300ba036c0688e17172a2f7c5658b4b0182085c021815d19b1067617e80a717d60f6c5f382ff15862f92060c0c1192a2efa0cdc10517cd03ce099843116f103b62658bdc81d3341c70940e1823e28ca053c0dd01c20284040409f823e2fb2044ca3317d60f6c1868d5117c902060838e128093066c0ce895501e602240248080811306740cd895508763754076809f03ce155c1a38af30972022400e4081813e03a404082c48093027c02481d70a7a32fc53b8689014e182c29841d784ee07b2024c09f009207b40eb81ee8093027c65f80490d1107be04f856303e2068c09c40f381da027c2b381ef01e609dc65f8caf07160a0433f846709f217dc2d3884303ae31920cec19d01db30b407686e9149a027c11d8567048103b604f8a4d087603b40d18b530a5103b604f8a4d047607fc16380ed0cca17743038cfe83ff027c526823b0ac6159c61682cf027207540768cb704a62a420cecc31033503ce406843d101503a6491843d1265029e3ed891e813f027c11386e9033604bc2b3800f185a12ec2a185550cfe19f42fb85eb01da09d446d8c6705122b440748cee813f066c0ce80a701e6069c04f40a78336067421d80a683e3267421e89b483db249421e8934833b089c168819b033a07b42b382770a7a0b8414084f9197e321c2d3867d08ce07c444884fb043a07fc1df88e885c3089c16882e103d90b4644c843d11490b3e13a80ed81da1f6448840ed887a) (ReplayFast.packedGroup 6 0x1c60388931101a01ec026407180f624d440680711172150c2a986850bae012c1ae822f10d606840e6407180e224d403dc4b1009501c620f890480972414497880d00ae012c45c8081003e0acc20a857d00f6244426e8a79011e174c30c8933062e12b427283a5126206cc0388a8103a102062568080809724144068057125e24d420f85590cfe1a1c02585b501320aac1588911012e03bc07b8c190249026649a8905083e026403d8910813313745118b6b126200d43d4404b8c6a14f4497801f00920acc5468c41009606f44888933124e0cd44354081926212c4497807b122222e425b880d120a32f432685ff0a9e0204493407b849e24d403d84b7120901ee406824f126a026443581a3095a01ea04cc24f00fa24d2047c65b1172023c498854d0366275c24e408f8976003c2568934809b22e449a8543009a24bc1ae886b04461acc302404d926a003c6ff88b90a861c6c127804d0aaa0a0434484f90c16197c43584eb19da133411484a7054e02b2040c8b9101a108c25689310a9a06cc258892f096e020432d8089918e38e2040c92f120a01ec0d1886b1262193c65e8911049e24d43278cbd122201f62be8b2a80f722e4498847b00f6193c65e848d12220acc127801f095624d203dc1b30ba6015c0e74071952618dc51c406f89622552036c4fb05522f0c4ff405f81e206242db405b8a8a2d1a02cc24314a1014e13b8272807b37b4054821880671cbc52e401f80a612b44c98059132200f444880330342007a02cc4b100a5007e46f81bf0a1e00f444881a9034e016441989910002014c4a5806100ae157c00f8a3e80b312dc029c0531322265c127896b09ba237c02486cd04d22472029c997007a0d744484041837e000201ec03d0082137c4c884b3132e09bc0418cbf0f961a243058c3b0e0101064cb826f00921c8a01ec83304de012425884ad1322264c01dc47b057100ce4198033132e237c644891c806715f446f84f10a720124019878b123900ce2418c2909ba3684225896a804f09bc11d8279168d00866b28c1d0869007e4198915129612b44c9847b11be06cc2a681cf0ba6174432785ff091a0c0471c401d9b822e72005c57d0ac1001625c8527018d00060008005172a007c519800b1aba100a005c005172a0654019812f004e2b2c00f8a33004202f40208065003a2fac0028b950a2a149c5f88bdf042e002c03c859519c21d0c0ac8e3117dd002e0f381eb03e62f740058bbe806700741968bea803f00745f58331003d009e0028b95004e052c00e8d1717d5009e0028b950002064c02d8a33000a2e540b88b4b021e355458a401d800a2e540ca801d000a2e540008147162a009c519810f1aba2d2a013c05b003b00145ca803d02ea2fbc02c8033169600745f28a330806043c58a83cb007605cc5f1802700a603ec0a4851080b300745f280011901014e2b98bf0807b009c00285a9172900ce01380050e962e52013c01d17ca00145ca8001190228cc0138d310805009e0138b4b000a34c45ca4027806604bc000801d17ca32045198005172a043c58a813f16f2058c1e58acb146600841d2832700a62f9c1ed8381007a0b4c1a8802680a728cc0208bdf00ca041462e8bf1177e289c60b403d97be2b2c24a8493177e289c10680d4806700140ca8b94804f030c710807a803b000400e82fd061a018c519401d95960d6c15583a5000a2e54013801d0b2200ca00ec005172a00741ad80c3007a079c09a403d800a2e5400e835b018600f40978e210e5500f60028191172900ce5f1806f00e201cc5bc8bdd06ea097c38b4027804e28cc5ef8acb00660d6c2cc86210c5a19c457a81e703d62fc45ee84cb045a07845f484bb033100ce51986130b26016451380ff000a2e5408e810f17da2d2c019805f17cd00ce0b88d390c29009e565800100c60ccc1928bed056e2f9a00ec38507062fc41d18bee800b00040028a33003a2d2c086868f162900760028a33000200740198beb004e00046408be51b020f646cf8333192a156c5f3802b177e2f7c56581f31a3500ce002867b1465009e5f6811b0cde2c5200ec0051466007458a811b17da33245f28b79162a04c46838bef003e0bf4197832317d60914066846d013e016c565401f8002018a00ec005146600043374005800a2b2c0288183023e2fb40748119162a384c6b2810b035a2de41ec824502662cd45f3805104962efc00e8be51be60a5c17286110b2e34ac3958bdf0a4e2faa00ec3cb10a100160288183023e2fb40748bef02c2046458a8e13018a01040008033010205f40bb8b79021606b4002808f049603ec25f83cb08422cc46f98150800b09145f383d900ce2f8c019806d029a007414a800505ca184c66b821504422f7c2888bf0800b000417e83db1be60dbc5fc4001804e029c5f58001000a2de421a856f089602745658133026e2e5458a80d901be2f7c00f80390076289c5df820d17ca07cc1ad87ea803f00040028b79013a2b2c09b8b15004e2b8409780fa800b000409785a28003029c5f5802717de0e0c00f80bb013a2b2c0328089172a036406f8a3317be0104010800108d200f45f68be700a6017c5a580991a8a2de4002807d00f22f8c0bc85948133008402080650b7633442c9859b0136016411b807880fb03645198dbf027e043c58a405f87d21bd2029c027007a)))) (q (q (ReplayFast.packedGroup 6 0x86c0078077097604bc127807910ea215444285430aaa19fc33e85f70bd610642a18865029e2b44144812903b613dc2ed407980ee120c2a881510436093c012845109061544018807700f210ac3d140798436154403b8025049e120c018800f176a01e420c84eb0e8a133426984f903aa2d0c487814f11a901e6012824f090615440188b670aaa1a1432c897511ae01e42a7882880f3086c012824f006a25f2012c077049e0124012801f18a601e446b873b128229bc20980d50cfe19f434485650c9e18d42f5860b078214cc03d80a71a6a2824628848d193212641c8807e80f3093c012801f00ee314c024848309ba035404a4025804a032403b8483012a0094159840f0ab21a243058049145a1594127800f0436006c06e80e9001e086c0538a09018e3142012c077049e009449f88d300f22434644882680f3106412788d3001e25bc129889b12190096012807709060252012c4dd0092086c097801b0832191c15883a90b16156451180870cfe1a1434383d90c9e189430d8649055a12441af8363062635641c480bf004a01e46b882ea80ef086c63880770a7a155402480870cfa31a400d86f7049e030c10d800f01b208ac344860b0e82038a06cc24f0e820134675890e8187221442a8b331105021e12782690a7a155433e868718d219240438105003e1ac4675891a810f09a40268269121a03644874077810e030c07f84af00ed0416064804c81ff137451182b514d219f42f58049049e120c3918269059609a46bf880a80ef030c043804909ba01dc26e80c904a22482061ca5b0435021e10d8a5b0186006c257821b049e0374043896f11a629a413c867f071617dc22a844d086a24340938288810f093c007821b081e021c074c5590d12182c3a088b301c7163c1b98cff018f11540c180e2810f103c2ac867d18d2086c00786d508aa1134542834b067a021c0d380c70171038e11a844d05762b7419e40dd90aa220465f8279081e19fc2c785f708aa113421a81d9181a2192061c0eb009212bc03dc24f11ae09e400d87390e7615444be8a6907160a04344839109fe182c03b8565051a321c065816119be01060d9825d008101de39182690099006e00d807703ce1544039c25d002d006e26f853d03ce25646798cbf0cfa31a403984df00f61dd43b6801b08ca160203dccbf0d12182c33f864f0a7a01dc039853114ee37bc48187af055601ea03bc26f0a7a012426f8cf280e704bc10d40318062004c0ca403184ba00c400980fe80731f1c0c68980806301dc018801301d6273401c8073011e1ecc074821b09ba1e6a039c0eb164601cc55e801303ce030c1c983b901ba198c15380f881870f640618ba4807300c455e8077002603ac1ec81e7174600e45d2835501d2030e0618ba1060a346c5d383c5173d030e5d280c300ca038c5cf82ed1abe0c2c2ca8ba712a20fa41f2855b1a2a2cfc5d48b9b173a010c0bc40e385462c8201ccba300622af403b801301d604145d08d1901c6345406e84f1041a2e7450b803906322e7c1ab820b0436345c4a383c9061e37ea082cba300622af403b801301d61f2416e8d17079a2e7c331835701d3023c10d894680ef004c311825d077a0dc2018c0130cea03ac01885cb0b8e177c050825d020e01dc07f82ed02a101de1e582a08063097400980eb0cea065401880ff02a20bb4331805d81ae3462018c1950cea35cc05081070b5d004e07b801308a2055404580eb073236ac074807714ce0fd2009c0f71aca03ac009805d001e114461b8dc101d200c404587550a361ccc0f28df681d3114461b80eb010500c613f8451186e09745ab80eb05ae00c429a405d88a230dc007825d16ae359400a8b0705820a8c08281571c221ccc346816f00ba0a140748150820b050401585ae8027114461b8b5705b6255419a8013054a144c173401396ae03ac00982d681ff1e9410d8d4a803b09fc00e40eb81d6108407dc31d1a2501de15e8b568027004c2758d57010e2b4c03b80c703d103ce3be818d108903b668980ed01e5039616982d9006e0392076c0ed18c503ce1e983f1073e0fba076c0151c6a041a030c06300c2029471940e99b821952070c5e714ad037e25b84230155036e055856081b3159c22b83f9186503562098a2c81a3063c1bc40cd89e60a4a013c549004d031e27581ca800f142400340c586560612060c5490b6502f61348a0c817709b444940a99c821042053c27907150276333869f090a2b2204dc57d193e2b040558016812f027404b8c31013a025c1d780a7102e02a405d88231b1613c43f4826f1b8e026a05dc097013a02b62728d8a815310fc40e40a7813a14e429d808f0a82206204ec09d013e025c04784dd09be205c03e87e8813f12c404b409d8ede025c0c4881d08821fdc69685390962023a04dc4ad1041026613b82fa812f209440e8d6f100d023e483827704d2023c4b187b5190d023e2568277011e09fc46584f10afa09a440f895f1afe32dc2f6858d046a17dc3538c671b7a075427c84fb037e0824295823312c2035c11f8bf909a1023e40f887b0a62180c30285f70bde232c6338d7f036e07544af825312c102064f088f480f70dc439e8201028617a2038c1bf048d0136026807b12690136038892f101a154410d824f009a24444988a2305560ad45db801e80e312cc038407b896e) (q (ReplayFast.packedGroup 6 0x6cc0c687a0800b13d425484b3006e38740628004806f070c10f81c11b9a2ffc4ec4005896612c404184b3045e12c42548e1d006e00040408095000200fc0d9800511a223741d480e0812b08bc2588b190952020425984f5012e201467e851701e609e4057840d0ebe20ac41d40379c3a08bc25984b10952020c01b8d7315d227f46c480a5144e354404b80f301cd02462868e1c8113022404889a709ea06a411288eb04f220f404a80ab064209fc20340958122269c044835d096a00fa048c09109ba135c4bb89ab134623ac127803f02b630c4353892b0fa6182c61a409191d609e404484f10a72268c00888f9007e362c3e94089913a02244d384df107a23ac0d1822304f2009c301813909f20754327889d047602244d381a304de06d464d89771b5226aa044c89d096200fc0448ae71345022641e822311d500a619a802905761134542834b0e19021e1608496810b1414561849680fb06cc24c81bf000215340558dcb04ae17c42af8659011100360d181a10932120c29c8853037e372c458826909e2367421d800d03aa09842fe85f70d4e15a403e86031b7a135c24388c319fe13e4467844f0b9208d40e280e517e500362a28207046a2d1c27c84fb19da233a004c00d001101ee0068e0e80f300342d04077801a16aa03ac00d19bd01ae13d85390a920eec22b8ceb07f202742374033806631ac3684069900220f4510884080cf14ec69b403b84de00ea032c34702fd00d63298d74802b116427e86ba801b003433f8078801b00342e0801500ce0194034835d006a01ac03a80ef01ee1adc138813a80eb06842fb807b002a093c2fb807b0c9e1c5426e849105560dc2035c0150aa23824043801501ee080401440698122178400a806500d208bc0d080350dce1c4c36540358bee00d2006c06b00ee01d40438b2b010a003203ac5f700ce01a403a4077810e024403b809510e21baa04ac1a10bee1784032806904de07d411d80a6812302442fb85e100ca02546fa80a780ce01a46c286ca812b019c05640918bee01ee033806900f501ae00a853700d6025422180a7012208bc379826f1c01024603385e103420244056c5f700d2361437340a78bee0054033806906ba01ea04ac5e1002a1d1c11781a101220d74376409180ca01a413781fa80d718942fb806900d61c0c6338718810f003c00a407b9b0a1c7203cccbf002901ae035806509ba0d8203bc22f002b01e403b801503121b8c52186030b82347c3784079802a062403c801500f6347c36b407b8b86182403c86c91486005203cc01504e2019c0328069047601ec03c81f90ac604f42e186091a0101ee0c4801480f317743038d0080ef01ec0338069002a09c42208d1f0b7e17146718d8500f21c5403e871d096201da03ec5390f8901e603e8076802b01ec00a86b700f217dc301807f831e0dca03dc04d00ee019c36b8709095a2cec1334079802a019c0348d850d6d01de00a86c70eba347c2df8ce30e4e00d603380691b09005600a870f002a1d7400a80670e4e00960c785f4802b005403b806700d6019413f8025009a1b9c37e826f04f22e2456f89cf028a01ac034857d1b2630c46d0871d110e1c54392847d087e3632012c01500ce01a46c282770bfa1a9c4fb807f0af1005613f8079002a10c422a807700ce019401a802504ee2abc1018d8a806b019c03480350dcd01e600a843100ee01e403d86e700ce01a4365818f04762dbc1668b7a80f7019c034827704fe2dfa03cc06900ce005422a804d00fe161a00ac07b002a021c0a18079028201a413f8b99163e35940868b4e810f01e4032806900f609fc567407b84f209dc37e407980ee078c2648d8a802b01dc00a84cb00ee00540f1801500ee019c03284c900f22ae404a808680f3005426480770d9e01e403380650122025455380a7138a2adc235807a814f019c032855f155902561c9836701ae12dc1dc409180ce01942be84ad096e37841338c6b15522aec24d8ab280f30054264807700ce019403c8ab5010f15f429586951a0501ee03b857d096201ea03cc015099201dc2be807909621d4429c807a80f3019c032846d0a561a546818ca3154d00560338069170a01e4056801480f7019c034829b009a1bc43a88d8509be17f44ab8568802b01a40338b87002a1d6427d807a802b019c0348aab00ee04845c0846d08d22dbc5c180d3010e37841b58091002a254a043c06700d215745be407980ce01a45c2857d09f22aac03b806700d201e42638de116de021c23685151701021e0338069009a275403fc54500f712b41334079873a13e4555806700d204845c0807908da2dbc0698de106d6024400a834e80f3019c0358069009a1bc43ac8d8509b63774261407789e2362a03acd850e2900d637185490b0d009637e8bd70d95006e07b842b1ac5004624185510436093c03b802508a201e426e801b00622ed41558151002210fc20c83a90ab219fc34386250c920d8c03a84788023120c03b8551001e006c012821b049e00c45da807909ba0aac00884eb16ce01342aa867f0d12193c2fb860b0922068401a8a4111e100d601280350435006e03c84dd0036086c012807700f621e41588011006a228203dc079004a01dc29e821b0906025421f84dd08a20ac420c83a90aaa19fc34386250c920d8c6ac807580ea060c44540798036) (ReplayFast.packedGroup 6 0x20c05c856d0082014c00780110aa2130400a8e410132156433f8635012a02dc70480ef0d4a2a0a04ac01101060054720855901320104029800f034e025204cc0111ade247a041c083013200444d8804d191223ba05cc04100a6003c2758e1e816f13ac70f8085889a0d2c542870d0109014e020806f197e1a2430580990022014c43680a9978e0132029c0150022003c720805300222d3400a8cbf0d12182c33f85370092192c05b80a909c235bc43640a98132004405c8912802b01042a880c30029010605480110081031611481bb0a1633b2061c0f714b61ff205cc0111ade14c444f4099802202a44078d6f013102a625980148133005400884b3107d02563438649067a115454b408d98d20262041c4af002901e6157800c80e301c401f4033810624e401989a9136a223c1bc4033927200cc49c80830fbe26d44478c350c0602341bb80791339023604187df127227ac4da8c350c0618d41388563011a261c018899d01521ef41ac8bc4811b24e44f580830fbe26d461a860118d2180c2fb827108960cd44df8c6504c612f40938d870af500ce4da8033115502165ff81dd0171020e47d8939010626d42268025810a115421a8127004902160c78af6810709a449c4079817a23ea025c18f00f900ce13b826f03ce212c11d865f0c0618042fb8c690066261c025807915fa192c3ef8073009101e613b884b0cbe00cc4c386030bee079c65685e9024e29ca025c2770a5a15e463284551b061cda019c60118d2180c2fb860b04ee09bc270843f00ce192c4ce852d0af2083c539402f803a03dc0628d62805b101c056402189060074010819503020e843d283b3175d00861da87e70a720074010839b009206543d28bbb177a00b4019802f0d2500b600e87a500920e6c3f3853906a20bf4016803389ae360c2bf402d8706192c34985b10c0605b40918bcf042a08f403c40298a722612010c4830896008413f8029032a37fc019802d02062d040888bae805b120c2258021005237fc0ca827f006607dc0818b03005a0d0a019cb51173a0454613402984fe09741d9867316a2309c061811118da2c9200ec4b702560df44f9833f05860dc469f802915c203dc341801c8053050c6b0801d801e097400e4015805208bc0d5800f09ce0d742a8800d002a102424a8bb709520f4402585150a4e320c12e819500020f1c3318df908c60724019404b801a097404282ee802b02342d6800f00520d742418551001a020c25484090a7a32fc20f80010d12182c04a804b0446005204ac5510052020c1ae8d29001e12a465f86890c1616b420480010092003420f853d011a120c391804b002a138404a408d8052003c1178551010612a4240808c812b21543cb8bb111ad012e014835d0aa200340418af1191e107c58d804b09c21f943f68c490ed1012e3fc8771189220a2014c011018e003c0258e3d0082114407b8bb71ac614f41fb85550cfa31a406780950306283c014409589d6055c1b48094819f003c063804b008214f42aa86890c1603dc6b183f71c7a038c45d404b80960106020879f0312033a025c55100e6031a014c6d508aa1c7c0258b3312520cf40d38028819f010429e879f04e238f43b140cd819601d2063c0c70aa2003420f826904ba003419080cd00ae203a066c42d14b1031e1a4800d083e1564344860b018e282413c818f04ca20fa063c041001a107c2ac86890c1619f4634800f18a2282406386d4819311546c140c5802610aa061c023173902b63fa8a88814f14e435a40a58836003204fc047093d026e159800c812f068c0e940958e161332020c04104f2086c00785430aaa0a041c5867f0cfa1a242f5860b012a33c414640958bee02543ee825303aa319c3d54095842e0e4413c84bb14860584065807b8a0219b4320807700f6011412a4041843612642a185510aaa1a243058095189201043bb40958a861554344860b1a661f52047c0cb02c201d203ec26905a901b6006832100ae370413f8a50801b027c00688cd04f2029c047853912b601b4006809509ba17344a2406d801a026c04a88f91b161eea01dc4dd0d350036053808f012a15f404b807d04fe025c23d803b014a0254458800d04d2194426e8b2b118500ee04a84b1012a025c052808f0076214c13c806d10fa14e404d80ad0c7621d41ef8d8b0f0502b604a857d10a6026c63b87830312290c3008c6902b5029e2588094814b10ec04a857d013615c204fc4ad0129026e04d80950ade367201ac03503f9026e272856f012a30bc04b80a5011e14e436284d51b9609fc0568633014e194c04d809f047621d46ba887c813702542b78c2f144a026c055838d017f06545ce40ad812a1ecc04d8048814f029404785390d8a135463d40a58ade2d4c04a409f847621da04ac151014a027c1ae8083197e1a243058095014e340413c88c9031a1e52053c65f01290296052887f012e234411d8027044613e430185f7121605442ce81b703aa300c4b340a5800a054204ec0f511fd020653d80e4802b154c344860b0d0e192400784bb013a34a442c885d0efe054c00a81b10101027613c81b318f222840d7878e812b214c3c18c4910f1020620c8441031a1b6c1db84791a02281c27180cf0dc201da00ec7a5003900160d484f5000a0afc0664037806e03ca002c4b104ba001201bc03f0102))) (q (ReplayFast.packedGroup 6 0x484134864b0cd617b4322869f19c631ec34980cb006e042404c8111030e037465a89ff1afe08e4239807a806f12ec225809d068e00f4144402f804a14ec0138049004200bc155809b006e012c08440378a760ed43908035826a01f2017c269002a01246154025804e009401a80150886008415a826903fa019c32986270bfa28e401f8af304a60cdc0ea835f18ce0364257802e806b009c0028033004209a401a4027824a0084024802701c6038429d864b0c0601fc06940278092008401380530a7603940ac80b6804f00dc0248021007214ec1bf80e7004e12a40954039832e09dc31e804c806f21c401c8137006e008403580e30082050c00f823b00ca063413580930b9e0f5a035c039006e008404181370a76192c301806501a6038461a80fe80cb020c3258603026a340201cc03900de0dfa01cc1250092008401b864b0c0600e405480d2807300843258603007201f40c780e0807314c401bc02100a6026429d8443016e01f40c780e48043008401b8123023a00e4270806f01a6038406b80c1018500e60108037024601bc0108037023a048c08880390182035201bc021026600840328037025e00842b280050066137413b809900720a3c30186050bee17bc035803f1afe0442035c25303aa2dcc088403780d6008401b811080d700842b18565006e026408d8115020600142a4844d1b4200cc084806b021a02140d380810a060314178408184ea159401f800f167606cc1268127167a2852032c0d5006f13740124021816a00cc26b80150042022c01b84b91bc6114c28185c91a2e14940408720806f019405a803309ae005404e8565006e1a9c0648b8a806f182c2c685fd06e632645b98c61006d022e05a803309ae005426f834715e6025401f4065816a00cc26f80d3004202d401984d7002a112c1a380650172378c045817f140602f428c85c9010101960638021009a03bc06780b50066135c00a80c90bf5008605f80eb016a00cc26b8015076a0194214802081d702d401984d7002a02fc13f84af076a13540df844b1b0611840af80eb08be1c3428381dd046503ae1a38d8315da054a05fc0b50066135c00a84af007e137c04ac141018602540d980c9074d02d6037800510e204840028565002a136c07080950186035c2a484a902aa285201ec127087100c60ca8135174d004e05a8107002602fc01e80eb04ba06540188135089e03e464a8d17142e03b409e813117422e7c1f48150820f02fc01e8a8a81f303ac05a813f014a2e9a05fc0eb016a048413f825d1c0a0c845288057020a062405f4087820e2a2201ec087016a03e424a803d050503e61b88087849613b404380b5007a03e207dc25d032a04d45cf8ba10296051c0768b05142d03b612e8195026a2e9205ac4b7095a108c68980ed054602d466a40ed81da2d142b68249198503b607d84ad01d903ee21180fb07a503b621180ed07a502d605a8107102505660c7827718b5055e202804c82ab06cc01f415388c2117c3a44151832a097415083cb0b5d053e13c8a20829b0bf4172400d862a00320a5c2ff00190526182800c828f0c0c006413d860e003209dc309001904c6186800c80ab01540064129861e003202bc0570019042e20a800c81ef0c0400640f586220032079c401001903be206800c81d309a465b403d9bb200f206ec449172102f627787348107012409d8083026a02f2041c0d90882020a06bc18d01fd02ee05c80cf151e0132057c53b11ee229c4c1826f04f215d2038c2b1001900be1d4800c804b00140194015802a0014038810b027a0094017801480e3009400a8351006203a401984dd0a7201c407b8131088e192c322840501dd01c6077802518e210fc0068401075203cc13c82c8802b01c407b80bb015e01c407b80dd021603bc00a80a4815f01c407b80dd01ae042c22380ef031a02bc006801589660054019823b0815035e038813c817703cc05d80ee815f09bc1d480af04f203ca038c955025203744aa80330a72035c07a8025002a03cc0778bd708ce02f2012c071004a04a40378071004a047409ec0ef01ee02ec079402581e601c42b2813d01ee113406b802501dd04f6079807101de02ec099c005027902ee54784551b86035c09380ba81eb09bc32586030a620052038c04901ea035c13b81330a761a4c0c780ee801f003c0384033801e00ca036c00f00d900860078020813b003c04e4037801e00da0a2c00f19f5050e00786ee8073003c01c403d801e00f20a0c00f037100fe007803e827f003c13e413d801e239a09dc00f18a904e600787e6826f003c2444135801e1e92099c00f0ec904c600787528257003c2c14129801e32b2092c00f0dfd048e0078cda8243003c6e0411d801e2d8208dc00f0e7d0466007892c822b003c4b94111801e2372087c00f1119043600789788217003c4c54109801e2602082c00f0ef9040e00787c681ff003c3c840f7801e1f8a07ac00f134103ce00788fe81df003c4dd40e9801e26ba073c00f11c90396007884481c7003c44c40e1801e229206ec00f115d036600788f481af003c49e40d5801e2462069c00f10e5033e00788c0818f003c49240c3801e218205cc00f0f6102de00788148133003c4184095801e1fca041c00f0f41014e007883a8083003c3e84015801e213a008c4e906ca3642007c05306ba) (q (ReplayFast.packedGroup 6 0x1c0168279000609fc13781e709320f4401580fd0b12115401983ec808709e413f802d002613ec0038009002a079c24c8849106a0f4408581bf00662c22015c4e5007e09e401582350a5600cc1f9874303ed00ae714845507e9002611181b3047618142ea81d1001e015a003c27909f600240218d4f00560054007800704d209fc0018b4d04b625644338057082e026c52f4043801209e424c803f001e06fc13f800305b6010c22688c4808706cc02b8a3480130054004402580ae0092004c4f909fe13f427d80090a8a010c0d980330932003c01680030026011448f810b00ae06fc51f404584f203a454f82350bda17dc5b981d5008a22a427284ce808b003c13f8003005a004c01f803309e20b6c104852b06da08fc02e801c808700cc0078279005a09fc0018013002a203c41a86d90216013c12b8a6504b201540808113033e01d4148400984f213f427f85450a7211ec0048047008a010c02986770c05011623d82790a8a0112023c47b04f215140d980590086011c6b44059836609e402c8255002e11ec0d9827909fa13fc2a283d900c6127c33086590c161a8c146828f0daa08f40b08077031e0eaa031c0fd00660b741f84059836600cc2a285f10b1a19643538e390daa0b7422a83ed002d002623d803304f213f427f854500b206cc6bf83a7142a17c42f7845502c219643028e39051a0b74023829f07c200241f68613029a00b202cc2790a8a0164022c2590be2013c32c8045013d01660078033008603f402c845507de00b2029c28f00a60a3202ccaf71c52014e0ae80cc809f16342f786a70c0a15e4147808f0519012e027804b01ea0524530404f94c6312c09d8c4e8097299409e8c4c8017002c3e740318062012c02b8a6a809709fc0208c4f0252298a020c6b1013638f2002cc31000900fe2be8004800309340004037800a00d42be84b111c2137c26e803710ad00f600587cc8073002c3b940379bc6234a01ac00b0f3100ce002855f000100c6001827f0fea298c6278117023e2d746988bac805f042c052801e805b02ac000402b9b460012003c0050002037c003402784fe042c16987f5188d00960858a648043001c00982f7079d005e000800f0155002e024800b002e005400288e1095a26640d988e10a9209e413881891429005e005800d800a12c441a400b803e00142be818d0a7209c40ca800d096e000c13f86b114320b6c47c828f09ba18142f7800b00ae1fea005c005031a09c457b800b095a03244b78d7f104d00360c6853904e20034696807d1169003624184df13361b9442b80c915ed002e0c685391a5a137426b844b12e1000600284b7000a12b413f800d000629440058021038200040128c23002e004c0248027184204a40988c250a4e0164408885f1081009e006827f000629440128c23002e004c01081c118fa335461280f5184e0fa462e8e110059009601081c1000209fc006800314a2002c09d813d184a149c02c8811108209a4034801300921ef2005c021001a12640e08001001e000c13f8a510016005c013875a802f0bdc1ca80171841002e002800d001e09fc24c802103820004012875b00062944258800b07d200ac612813118420a8c6a88a751c222fea015c005001a008424c81c10002003c13f80250eb6002c1f4857d0962004c0018c7d0a4e147461080590d1602b463b8194804b00340018a510932009c6858c2102620092013c00d00062944611813d004b1454612402184fe02cc006800f00061ccc043401782623092006c005096200140108005001e000c71e87f51bfe15f400680130ac21ac404d805714a60b4c2778c7709460f140ca818b01e2276a006c499001e000c71e87f51bfe003400b805705ee0be41ca8d7b009e2edc648400d9a1a152c6ff80f309320b8c23d80490d62026c1dd83c10c72194c30d8659091a00340e38e38804312b445e401d803a008453081291899008607b814714c900766238a5f0276310a00dc4ad0009005e00187f505c6015c52a400386420014015827f015614142918e0300c61d8435e801301460284096820503be000c55f85f90f0e008c085855f175d000e35884a3182603c40014007800a12dc003401589620012007c4b70009001e00280130ada036a002c005000e003c6ec8090801f001c00a80050966004c12e837b001d00560398004800f001c01980050026005426e810d01aa03440844015806614e400a81390106192c3228035004d00560178007002a005c0908024802b006c2788005002600540a280ba802b04e4041800700660014009801509ba043408181091542044200ac007006614e431980210ca601c44f6801d0029006e00280130035007613485390ad219ac4fa85fd0119001e01985390062020c09c8007002a135c3198653000a0074090844f002623b463a89ed08aa0aac21983d50be6178c07d4007800a007400384b8806300146f38212802f001400b8013015500be6388004804f0014009811902ae02e2012c0250246020c0198539032e041404180330312029a012c123006614e408783df01fd003e0028013085600c2003c007001d00860028013021a0424088846f01a9003e2278013068e263c1a38432800b001405b80cf04ba003c257806c800b009c002837f0066008402480250096007a012c0250a760124010802f0976) (ReplayFast.packedGroup 5 0x1e006c0068003000200140054001801a000c45e801509de00bc00e880110221de4000854919c9000e00484ef00061fd42a2800716aa00bc35388c50c1637e41474003802a000c00f80110066010a008c4ef0136004402b810b0026304c024805f007e128a008c47b003e001c2a28577005e1a7c35087930c9e197402d89f909190026022801509de00bc01a80170072001c004400d8022008c00a8025001a0084023802b08f61534003801919ba2d52012c0450a8a001c2bb801f0d3e009401480370c9e01c451c40238022000c00a802d00461fd40208057021600cc5364023802a00b413f80030046009c04d8a5f0066311c07a80310a4e303c0e481bf17e5009e00f802d04fe000c46c805700f2297a011c015008e00cc0134011917a00440118801102220b400a853b0002152413484430076211a008c8bd04fe000c01e801500ae0044016804d14bd00f645e827f00060054016803d00ae297a01ec0790095005e00b803c8063005c0184041802e010201bc017006d00d600b80348093005c024400d802e0032013c017004d00e600b8038809b005c0bd404b802e33d2023c0170d15011600b86b0807f00fc6f1402f807e31da016c01705a500ae00b88268053005c469400b802e002a012c01711c1008e00b88368043005c3fd401f800e06cc13c86fa802737bc3548096801311ec3074001800e006c00084ef09e2002442380af0023005c4cc40098002006c003800f09e20022000c0070022006c0108001001e0026016827f0006004c45e80490046002400f80291129008e29c88110fe2210426f81588043211c13c89b1029e0224009800f1332007613f800300110006000884704f200fc4d8818f001e09fc0018057143200742b84001800209fc45e800f007e15c4019818f014a2ebc00ec44d032900060268017037e09fc00040178026005a000c269108209e429c8049003a2b343c5807d046a0004011834d00660bd200ec4d709ba26dc356897c8023001c00d827f100222f4019800f005a000c009802511c5001e007801509f6001c010802f000e0084015805100ae00b4009827f00661fec3ff87f50136012c00e8011004d00ae24c800f09f213ec0038021005600be02b8802805731ac1734021801e13e424c800700560054019802100c209fc02286b1005e2992022c03300c20114021827f0136042c536839f06810116016827f0fea004c532810b0ff5010e016827f002638f401288e08057003c0198d130059002602b810b00662992003c00f09f6001c004803f04de010c26f802b005a004c41c809b01621e74417844509de31dc3bd402b89f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22029 : (runProg 6 (evenMask 217) (s22029,get4 s22029 0) p22029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h32 h63 h64 h76 h84 h89 h90 h94 h96 h109 h112 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s22029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5097 u84 84) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,Z6759,Z1108,Z1108⟩,⟨Z2247,(R Z7648 u28 28),Z2247,Z2247⟩,Z3614⟩,⟨⟨Z287,Z5258,Z287,Z287⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),Z6877,(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨(R u12 Z499 12),(R Z5522 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1820,(R Z7072 u28 28),Z1820,Z1820⟩,(R Z2848 u56 56),(R Z4330 u91 91)⟩,⟨⟨(R u71 Z751 71),(R Z5736 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1984 7),Z7338,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3320,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5133 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1149 7),Z6789,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2270,(R Z7733 u28 28),Z2270,Z2270⟩,Z3665⟩,⟨⟨(R u71 Z320 71),(R Z5293 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u1 Z1675 1),Z6897,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u116 Z2645 116),Z3883⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5546 u93 93),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u116 Z1852 116),Z7121,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u120 Z2920 120),(R Z4402 u93 93)⟩,⟨⟨Z864,Z5784,Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z7446 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3382,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5173 u84 84) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1212 120),Z6815,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2364 62),(R Z7765 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3756⟩,⟨⟨(R u7 Z337 7),(R (R Z5429 u91 91) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1746,Z6938,Z1746,Z1746⟩,(R Z2740 u61 61),(R Z4094 u112 112)⟩,⟨⟨Z680,(R Z5656 u112 112),Z680,Z680⟩,⟨Z1900,Z7193,Z1900,Z1900⟩,(R u57 Z3021 57),Z4554⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5864,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2157,Z7497,Z2157,Z2157⟩,Z3452,(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5220 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1469 u25 25) u61 61),Z6849,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u109 Z2440 109),Z7827,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3792⟩,⟨⟨(R u71 Z369 71),(R Z5467 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1771,Z7005,Z1771,Z1771⟩,(R u62 Z2792 62),(R Z4193 u91 91)⟩,⟨⟨(R u7 Z714 7),Z5694,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1949,Z7265,Z1949,Z1949⟩,(R (R Z3120 u122 122) u123 123),Z4694⟩,⟨⟨(R Z1073 u93 93),Z6737,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2200,Z7584,Z2200,Z2200⟩,Z3528,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5104 u84 84) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1126 u94 94),Z6764,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u12 Z2251 12),(R Z7689 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3618⟩,⟨⟨Z291,Z5263,Z291,Z291⟩,⟨(R u32 Z1609 32),Z6885,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R Z2581 u52 52),Z3864⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z5528 u93 93),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1827,Z7077,Z1827,Z1827⟩,Z2863,(R (R Z4343 u91 91) u112 112)⟩,⟨⟨(R u32 (R u12 Z770 12) 32),Z5745,(R u32 (R u12 Z770 12) 32),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u7 Z1992 7),Z7364,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3333,Z4928⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5141 u84 84) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),Z6797,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7740 u28 28),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3689⟩,⟨⟨(R u71 Z325 71),Z5299,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6919,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u120 (R u116 Z2693 116) 120),Z3899⟩,⟨⟨(R Z621 u45 45),(R Z5553 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1859,(R Z7130 u28 28),Z1859,Z1859⟩,(R u120 Z2924 120),(R Z4416 u93 93)⟩,⟨⟨(R u90 Z908 90),Z5805,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2041,(R Z7450 u28 28),Z2041,Z2041⟩,Z3388,(R (R Z4972 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5179 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 (R u89 Z1317 89) 90),Z6831,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7775,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3762⟩,⟨⟨(R u7 Z341 7),(R (R Z5447 u91 91) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1753,Z6955,Z1753,Z1753⟩,Z2755,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨Z691,Z5663,Z691,Z691⟩,⟨(R u109 Z1908 109),Z7206,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u63 (R u57 Z3031 57) 63),Z4582⟩,⟨⟨Z976,Z6057,Z976,Z976⟩,⟨Z2175,Z7513,Z2175,Z2175⟩,Z3500,Z5012⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5226 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6857,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2459,Z3809⟩,⟨⟨(R u1 Z398 1),(R Z5475 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1790,Z7033,Z1790,Z1790⟩,(R u126 Z2806 126),Z4206⟩,⟨⟨(R u7 Z722 7),Z5708,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1957,Z7274,Z1957,Z1957⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4904 u84 84)⟩,⟨⟨Z1077,Z6741,Z1077,Z1077⟩,⟨Z2224,(R Z7591 u28 28),Z2224,Z2224⟩,Z3547,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5110 u84 84) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),Z6779,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u12 Z2255 12),Z7701,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3644⟩,⟨⟨Z296,(R Z5270 u112 112),Z296,Z296⟩,⟨(R (R u32 Z1630 32) u64 64),Z6889,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2586 u52 52),Z3874⟩,⟨⟨(R u12 Z550 12),(R (R Z5535 u93 93) u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1836,Z7086,Z1836,Z1836⟩,(R u120 Z2908 120),(R Z4364 u91 91)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5768 u112 112),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u7 Z1997 7),Z7407,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351,Z4935⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5146 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),Z6807,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2336 109),(R Z7744 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3696⟩,⟨⟨(R u71 Z329 71),(R (R Z5419 u91 91) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1724,Z6924,Z1724,Z1724⟩,(R u120 (R u116 Z2703 116) 120),Z3939⟩,⟨⟨Z653,(R (R Z5567 u93 93) u112 112),Z653,Z653⟩,⟨(R u116 Z1863 116),Z7147,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2940 57),Z4494⟩,⟨⟨Z924,(R Z5838 u112 112),Z924,Z924⟩,⟨(R Z2055 u56 56),Z7458,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3433,(R Z4977 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5208 u91 91) u93 93),Z141,Z141⟩,⟨Z1358,(R Z6839 u28 28),Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z7788,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3778⟩,⟨⟨(R u71 Z361 71),(R Z5452 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1758,Z6978,Z1758,Z1758⟩,(R Z2769 u125 125),(R Z4150 u84 84)⟩,⟨⟨(R Z701 u94 94),Z5668,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1924,(R Z7248 u28 28),Z1924,Z1924⟩,Z3071,(R Z4651 u112 112)⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z6713,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2185 u105 105) u122 122),Z7535,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3508,Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5231 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6862,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2472,Z3825⟩,⟨⟨(R u12 Z453 12),(R (R Z5489 u91 91) u112 112),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1805,Z7046,Z1805,Z1805⟩,(R u126 (R u120 Z2813 120) 126),(R Z4227 u112 112)⟩,⟨⟨(R u71 Z736 71),Z5713,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1965,Z7298,Z1965,Z1965⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z4910 u84 84)⟩,⟨⟨Z1083,Z6747,Z1083,Z1083⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7596 u28 28),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3577,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5128 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),Z6784,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z7714,Z2259,Z2259⟩,Z3653⟩,⟨⟨(R u7 Z314 7),Z5275,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u1 Z1666 1),Z6893,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,Z3879⟩,⟨⟨(R u12 Z557 12),(R Z5540 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1845,Z7102,Z1845,Z1845⟩,(R u120 Z2912 120),(R Z4383 u93 93)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5774,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z2016 71),Z7425,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3375,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5153 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u32 Z1187 32),Z6811,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7753 u28 28),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3712⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1739,Z6929,Z1739,Z1739⟩,(R u116 (R Z2716 u84 84) 116),(R Z4068 u93 93)⟩,⟨⟨Z663,(R Z5575 u93 93),Z663,Z663⟩,⟨(R Z1893 u45 45),Z7158,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4525 u112 112)⟩,⟨⟨Z943,(R Z5845 u112 112),Z943,Z943⟩,⟨(R Z2078 u112 112),Z7470,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3443,(R Z4995 u112 112)⟩⟩,⟨⟨⟨Z164,(R (R Z5215 u91 91) u112 112),Z164,Z164⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z6844 u28 28),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u63 Z2409 63),Z7808,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3784⟩,⟨⟨(R u71 Z365 71),(R Z5458 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1762,(R Z6993 u28 28),Z1762,Z1762⟩,(R u62 Z2780 62),(R Z4165 u84 84)⟩,⟨⟨Z705,(R Z5687 u112 112),Z705,Z705⟩,⟨Z1936,(R Z7253 u28 28),Z1936,Z1936⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4659 u112 112)⟩,⟨⟨Z1041,Z6732,Z1041,Z1041⟩,⟨Z2189,Z7561,Z2189,Z2189⟩,Z3519,(R Z5038 u112 112)⟩⟩,⟨⟨⟨Z268,(R Z5251 u112 112),Z268,Z268⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6868,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R Z2480 u64 64),Z3837⟩,⟨⟨(R u90 Z486 90),(R Z5495 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1816,Z7059,Z1816,Z1816⟩,Z2825,Z4248⟩,⟨⟨(R u71 Z745 71),Z5723,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1974,(R Z7322 u28 28),Z1974,Z1974⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4916 u84 84)⟩,⟨⟨Z1100,(R Z6754 u28 28),Z1100,Z1100⟩,⟨Z2243,Z7614,Z2243,Z2243⟩,Z3594,(R (R Z5091 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5098 u84 84) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1112,Z6760,Z1112,Z1112⟩,⟨Z2248,Z7663,Z2248,Z2248⟩,Z3615⟩,⟨⟨Z288,Z5259,Z288,Z288⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z6878,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2560,Z3861⟩,⟨⟨(R u12 Z503 12),(R Z5523 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1822,Z7073,Z1822,Z1822⟩,(R u120 Z2852 120),(R Z4331 u91 91)⟩,⟨⟨Z758,Z5738,Z758,Z758⟩,⟨(R u7 Z1986 7),Z7339,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326,Z4925⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5134 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),Z6790,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2271,(R Z7734 u28 28),Z2271,Z2271⟩,Z3670⟩,⟨⟨(R u71 Z321 71),(R Z5294 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1689 65),Z6898,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2646 116),Z3884⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5547 u93 93),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1853,Z7123,Z1853,Z1853⟩,(R u120 (R u116 Z2921 116) 120),(R Z4403 u93 93)⟩,⟨⟨Z877,(R Z5797 u112 112),Z877,Z877⟩,⟨(R u71 Z2023 71),(R Z7447 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3384,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5174 u84 84) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1224 120),Z6817,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2365 62),Z7769,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3757⟩,⟨⟨(R u7 Z338 7),(R Z5443 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1749,Z6939,Z1749,Z1749⟩,(R Z2743 u61 61),(R Z4096 u112 112)⟩,⟨⟨Z683,Z5657,Z683,Z683⟩,⟨(R u109 Z1902 109),Z7195,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z3022 57),(R Z4562 u112 112)⟩,⟨⟨(R (R Z969 u81 81) u91 91),Z5957,(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z2159,Z7503,Z2159,Z2159⟩,Z3456,Z5006⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5223 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6851,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R (R Z2452 u112 112) u127 127),Z3803⟩,⟨⟨(R u71 Z370 71),(R Z5468 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1773,Z7012,Z1773,Z1773⟩,(R Z2795 u56 56),(R Z4195 u91 91)⟩,⟨⟨(R u7 Z716 7),Z5696,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1950,Z7267,Z1950,Z1950⟩,(R u62 Z3191 62),Z4695⟩,⟨⟨(R (R Z1074 u81 81) u93 93),(R Z6738 u28 28),(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨Z2207,(R Z7588 u28 28),Z2207,Z2207⟩,Z3531,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5105 u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1127 u94 94),Z6771,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2252 12),(R Z7690 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3619⟩,⟨⟨Z293,Z5264,Z293,Z293⟩,⟨(R u32 Z1614 32),Z6886,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2582 u52 52),Z3866⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z5530 u93 93),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1829,Z7078,Z1829,Z1829⟩,Z2864,(R Z4350 u91 91)⟩,⟨⟨(R u12 Z771 12),Z5748,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u7 Z1993 7),Z7398,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3337,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5142 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z6798,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7741 u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3690⟩,⟨⟨(R u71 Z326 71),Z5301,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,(R u116 Z2695 116),(R Z3903 u84 84)⟩,⟨⟨(R u109 Z629 109),(R Z5554 u93 93),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u116 Z1860 116),(R Z7132 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 Z2928 120),Z4478⟩,⟨⟨(R u90 Z910 90),Z5807,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2048,(R Z7452 u28 28),Z2048,Z2048⟩,Z3390,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5181 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z6834,(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7777,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3763⟩,⟨⟨(R u7 Z342 7),(R Z5448 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1755,(R Z6961 u28 28),Z1755,Z1755⟩,Z2761,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z693,(R Z5665 u112 112),Z693,Z693⟩,⟨(R u109 Z1911 109),(R Z7217 u28 28),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z3032 57),(R Z4594 u112 112)⟩,⟨⟨Z982,Z6305,Z982,Z982⟩,⟨Z2177,Z7518,Z2177,Z2177⟩,Z3501,(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5228 u93 93) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 Z1509 62),Z6858,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2461,Z3817⟩,⟨⟨(R u1 Z402 1),(R Z5476 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1791,Z7038,Z1791,Z1791⟩,(R u126 Z2807 126),Z4211⟩,⟨⟨(R u7 Z723 7),(R Z5710 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1960,Z7283,Z1960,Z1960⟩,(R u126 Z3201 126),(R (R Z4906 u84 84) u91 91)⟩,⟨⟨Z1079,Z6742,Z1079,Z1079⟩,⟨Z2233,(R Z7592 u28 28),Z2233,Z2233⟩,Z3572,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5111 u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),Z6780,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,Z7707,Z2256,Z2256⟩,Z3645⟩,⟨⟨Z297,Z5271,Z297,Z297⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6890,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,(R u116 Z2598 116),Z3875⟩,⟨⟨(R u12 Z551 12),(R Z5536 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1839 u52 52),Z7090,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u120 (R u116 Z2909 116) 120),(R Z4374 u93 93)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5769 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u71 Z2007 71),Z7412,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3353,(R (R Z4952 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5150 u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,(R Z6808 u28 28),Z1177,Z1177⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z7747 u28 28),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3706⟩,⟨⟨(R u71 Z330 71),(R (R Z5420 u91 91) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1726,Z6925,Z1726,Z1726⟩,(R u120 (R u116 Z2704 116) 120),(R Z3947 u112 112)⟩,⟨⟨Z654,(R (R Z5568 u93 93) u112 112),Z654,Z654⟩,⟨(R u116 Z1864 116),Z7148,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u57 Z2945 57),Z4498⟩,⟨⟨Z926,(R Z5839 u112 112),Z926,Z926⟩,⟨(R u120 Z2059 120),Z7461,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3434,Z4991⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5210 u91 91),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1361,(R Z6840 u28 28),Z1361,Z1361⟩,⟨(R u126 Z2394 126),Z7791,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3780⟩,⟨⟨(R u71 Z362 71),(R Z5454 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1759,Z6983,Z1759,Z1759⟩,(R (R Z2770 u113 113) u125 125),(R Z4154 u84 84)⟩,⟨⟨(R Z702 u94 94),Z5670,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1925,(R Z7249 u28 28),Z1925,Z1925⟩,(R (R Z3092 u52 52) u64 64),(R Z4654 u112 112)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z6721 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z2186 u105 105) u122 122),Z7547,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3509,Z5024⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5233 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1520 62),Z6864,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2475 u64 64),Z3830⟩,⟨⟨(R u90 Z483 90),(R (R Z5490 u91 91) u112 112),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1813,Z7048,Z1813,Z1813⟩,(R u126 Z2815 126),Z4231⟩,⟨⟨(R u71 Z739 71),Z5715,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1971,Z7299,Z1971,Z1971⟩,(R u63 Z3231 63),(R Z4911 u84 84)⟩,⟨⟨Z1088,Z6748,Z1088,Z1088⟩,⟨(R Z2240 u123 123),Z7597,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3579,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5129 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),Z6786,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2260 12),Z7723,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3656⟩,⟨⟨(R u7 Z317 7),(R Z5278 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1668 1),Z6894,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2632,Z3880⟩,⟨⟨(R u12 Z559 12),(R Z5542 u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1846,Z7106,Z1846,Z1846⟩,(R u120 Z2913 120),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u1 Z814 1),Z5775,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2018 71),(R Z7434 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3376,(R Z4957 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5155 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z1193 32),Z6812,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2348,(R Z7759 u28 28),Z2348,Z2348⟩,Z3713⟩,⟨⟨Z334,(R (R Z5425 u91 91) u93 93),Z334,Z334⟩,⟨Z1740,Z6931,Z1740,Z1740⟩,Z2719,Z4078⟩,⟨⟨Z673,(R Z5579 u93 93),Z673,Z673⟩,⟨Z1894,Z7163,Z1894,Z1894⟩,(R u62 (R u57 Z2971 57) 62),(R Z4527 u112 112)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z5848 u112 112),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2086 57),Z7479,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3445,Z4997⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5216 u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z6845 u28 28),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u63 Z2411 63),Z7818,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3786⟩,⟨⟨(R u71 Z366 71),(R Z5460 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1764,(R Z6995 u28 28),Z1764,Z1764⟩,(R u62 Z2781 62),(R Z4171 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5688 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1937,(R Z7254 u28 28),Z1937,Z1937⟩,(R u116 Z3114 116),(R Z4666 u112 112)⟩,⟨⟨Z1046,Z6733,Z1046,Z1046⟩,⟨Z2194,Z7563,Z2194,Z2194⟩,Z3522,(R Z5040 u112 112)⟩⟩,⟨⟨⟨Z269,Z5252,Z269,Z269⟩,⟨(R u63 Z1566 63),Z6869,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R Z5497 u91 91),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1817,Z7060,Z1817,Z1817⟩,(R u63 Z2836 63),(R (R Z4314 u91 91) u93 93)⟩,⟨⟨(R u71 Z746 71),(R Z5732 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1975,Z7332,Z1975,Z1975⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4917 u84 84)⟩,⟨⟨Z1101,Z6755,Z1101,Z1101⟩,⟨Z2244,Z7623,Z2244,Z2244⟩,Z3595,(R (R Z5092 u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5100 u84 84) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1123 u94 94),Z6761,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u12 Z2249 12),Z7668,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3616⟩,⟨⟨Z289,(R Z5261 u112 112),Z289,Z289⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6880,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z2566,Z3862⟩,⟨⟨Z519,(R (R Z5525 u93 93) u112 112),Z519,Z519⟩,⟨Z1823,Z7074,Z1823,Z1823⟩,(R u120 Z2854 120),(R Z4334 u91 91)⟩,⟨⟨(R u32 (R u12 Z764 12) 32),Z5739,(R u32 (R u12 Z764 12) 32),(R u32 (R u12 Z764 12) 32)⟩,⟨(R u7 Z1987 7),Z7340,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3327,Z4926⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5136 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),Z6792,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2276,(R Z7736 u28 28),Z2276,Z2276⟩,Z3672⟩,⟨⟨(R u71 Z322 71),(R Z5296 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1692 65),Z6900,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2649 116),Z3885⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5549 u93 93),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u116 Z1854 116),(R Z7128 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4407 u93 93)⟩,⟨⟨(R Z885 u26 26),(R Z5800 u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2030,(R Z7448 u28 28),Z2030,Z2030⟩,Z3385,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5176 u84 84) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6829 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 Z2367 62),Z7771,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3759⟩,⟨⟨(R u7 Z339 7),(R Z5444 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1751,Z6941,Z1751,Z1751⟩,(R Z2744 u61 61),Z4103⟩,⟨⟨Z687,Z5658,Z687,Z687⟩,⟨Z1903,Z7198,Z1903,Z1903⟩,(R u63 (R u57 Z3029 57) 63),(R Z4564 u112 112)⟩,⟨⟨Z971,Z6037,Z971,Z971⟩,⟨Z2162,Z7508,Z2162,Z2162⟩,Z3458,Z5008⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5224 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1471 u61 61),Z6852,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2455,Z3805⟩,⟨⟨(R u1 Z389 1),(R Z5471 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1787,Z7017,Z1787,Z1787⟩,(R u126 (R u120 Z2800 120) 126),(R Z4196 u91 91)⟩,⟨⟨(R u7 Z719 7),Z5700,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1951,Z7268,Z1951,Z1951⟩,(R u62 Z3192 62),Z4703⟩,⟨⟨(R (R Z1075 u81 81) u93 93),Z6739,(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨Z2220,(R Z7589 u28 28),Z2220,Z2220⟩,Z3534,(R (R Z5058 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1128 u94 94),Z6772,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2253,(R Z7693 u28 28),Z2253,Z2253⟩,Z3620⟩,⟨⟨Z294,Z5266,Z294,Z294⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6887,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,(R Z2584 u52 52),Z3868⟩,⟨⟨(R u12 Z547 12),(R Z5532 u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1831,Z7083,Z1831,Z1831⟩,(R Z2877 u127 127),(R Z4362 u91 91)⟩,⟨⟨(R u32 Z774 32),(R Z5754 u112 112),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u7 Z1995 7),Z7400,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3339,Z4931⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5143 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z6801,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7742 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3691⟩,⟨⟨(R u71 Z327 71),Z5305,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1715,(R Z6922 u28 28),Z1715,Z1715⟩,(R u120 (R u116 Z2697 116) 120),(R Z3915 u91 91)⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R Z5557 u93 93),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨(R u116 Z1861 116),Z7141,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u57 Z2933 57),(R Z4485 u112 112)⟩,⟨⟨(R (R Z913 u81 81) u84 84),Z5809,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z2052,Z7456,Z2052,Z2052⟩,Z3425,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z1328 90),Z6835,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7778,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3775⟩,⟨⟨(R u7 Z343 7),(R Z5449 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1756,Z6965,Z1756,Z1756⟩,(R (R Z2766 u113 113) u125 125),(R Z4142 u84 84)⟩,⟨⟨Z696,Z5666,Z696,Z696⟩,⟨(R u109 Z1914 109),Z7223,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z3033 57),Z4614⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6309 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2180,(R Z7522 u28 28),Z2180,Z2180⟩,Z3503,Z5015⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5229 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1510 62),Z6859,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2463,Z3823⟩,⟨⟨(R u1 Z405 1),(R Z5479 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1793,(R Z7043 u28 28),Z1793,Z1793⟩,(R u126 (R u120 Z2809 120) 126),Z4215⟩,⟨⟨(R u7 Z725 7),Z5711,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1961,Z7287,Z1961,Z1961⟩,(R u126 Z3202 126),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z1080,Z6743,Z1080,Z1080⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7593 u28 28),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3574,(R (R Z5066 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5113 u84 84) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z6782,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2257 12),Z7708,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3649⟩,⟨⟨(R u7 Z309 7),Z5272,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1659,(R Z6891 u28 28),Z1659,Z1659⟩,(R u116 Z2602 116),Z3876⟩,⟨⟨(R u12 Z553 12),(R Z5537 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1842 u52 52),(R Z7097 u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4379 u93 93)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5770 u112 112),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z2010 71),(R Z7413 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5151 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,Z6809,Z1182,Z1182⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z7749 u28 28),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3708⟩,⟨⟨(R u71 Z331 71),(R (R Z5421 u91 91) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1729,Z6927,Z1729,Z1729⟩,(R u116 Z2706 116),(R Z4062 u91 91)⟩,⟨⟨Z656,(R (R Z5570 u93 93) u112 112),Z656,Z656⟩,⟨Z1866,Z7153,Z1866,Z1866⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),Z4506⟩,⟨⟨Z938,(R Z5841 u112 112),Z938,Z938⟩,⟨(R u120 Z2068 120),Z7463,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3437,Z4992⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5211 u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z6841 u28 28),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2401,Z7798,Z2401,Z2401⟩,Z3782⟩,⟨⟨(R u71 Z363 71),(R Z5455 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1760,Z6988,Z1760,Z1760⟩,Z2772,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R Z703 u94 94),(R Z5673 u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1928,(R Z7250 u28 28),Z1928,Z1928⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4655 u112 112)⟩,⟨⟨Z1023,Z6726,Z1023,Z1023⟩,⟨(R (R Z2187 u105 105) u122 122),Z7548,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3510,(R Z5036 u112 112)⟩⟩,⟨⟨⟨Z247,Z5247,Z247,Z247⟩,⟨(R u32 Z1554 32),Z6865,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2477 u64 64),Z3833⟩,⟨⟨Z484,(R (R Z5492 u91 91) u112 112),Z484,Z484⟩,⟨Z1814,Z7049,Z1814,Z1814⟩,(R u126 Z2816 126),Z4234⟩,⟨⟨(R u71 Z740 71),(R Z5718 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1972,Z7300,Z1972,Z1972⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z1097,Z6749,Z1097,Z1097⟩,⟨(R (R Z2241 u105 105) u123 123),Z7601,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3589,(R (R (R Z5088 u84 84) u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z5131 u84 84) u112 112),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u7 Z1146 7),Z6787,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u12 Z2261 12),Z7727,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3661⟩,⟨⟨(R u71 Z318 71),Z5280,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2635 u52 52),Z3881⟩,⟨⟨(R u12 Z561 12),(R (R Z5544 u93 93) u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u116 Z1847 116),Z7107,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4399 u93 93)⟩,⟨⟨(R u1 Z817 1),Z5777,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2019 71),(R Z7444 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3378,(R (R Z4959 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5160 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1199 32),Z6813,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u62 Z2360 62),(R Z7760 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3715⟩,⟨⟨(R u7 Z335 7),(R (R Z5426 u91 91) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1743,(R Z6936 u28 28),Z1743,Z1743⟩,Z2723,Z4084⟩,⟨⟨Z676,(R Z5582 u93 93),Z676,Z676⟩,⟨(R Z1897 u45 45),Z7166,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u63 (R u57 Z3019 57) 63),Z4535⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5855,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2105 u45 45),Z7483,(R Z2105 u45 45),(R Z2105 u45 45)⟩,Z3446,Z5000⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5217 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R Z6847 u28 28),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R Z2423 u45 45),Z7823,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3787⟩,⟨⟨(R u71 Z367 71),(R Z5462 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1765,(R Z6997 u28 28),Z1765,Z1765⟩,(R u62 Z2789 62),(R Z4182 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5691 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1942,Z7260,Z1942,Z1942⟩,Z3116,(R Z4667 u112 112)⟩,⟨⟨Z1053,Z6734,Z1053,Z1053⟩,⟨Z2196,(R Z7568 u28 28),Z2196,Z2196⟩,Z3524,Z5042⟩⟩,⟨⟨⟨Z270,Z5254,Z270,Z270⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z6874,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,(R u57 Z2512 57),Z3858⟩,⟨⟨Z493,(R Z5501 u91 91),Z493,Z493⟩,⟨Z1818,Z7061,Z1818,Z1818⟩,(R u63 Z2842 63),(R (R Z4315 u91 91) u93 93)⟩,⟨⟨(R u71 Z748 71),(R Z5733 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1976,(R Z7333 u28 28),Z1976,Z1976⟩,(R u126 (R u120 Z3301 120) 126),(R Z4919 u84 84)⟩,⟨⟨Z1102,Z6756,Z1102,Z1102⟩,⟨Z2245,Z7634,Z2245,Z2245⟩,Z3596,(R (R (R Z5095 u84 84) u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5103 u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1124 u94 94),Z6763,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2250,(R Z7688 u28 28),Z2250,Z2250⟩,Z3617⟩,⟨⟨Z290,Z5262,Z290,Z290⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6884,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z2579,Z3863⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z5526 u93 93),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1825,Z7075,Z1825,Z1825⟩,(R u120 Z2855 120),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u32 Z768 32),Z5741,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u7 Z1990 7),Z7342,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3328,Z4927⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5138 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R Z6796 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7737 u28 28),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3675⟩,⟨⟨(R u71 Z324 71),Z5298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1698 65),Z6917,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2665 u113 113) u123 123),Z3886⟩,⟨⟨Z599,(R (R Z5552 u93 93) u112 112),Z599,Z599⟩,⟨(R u116 Z1858 116),(R Z7129 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4415 u93 93)⟩,⟨⟨(R u90 Z907 90),Z5802,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2035,(R Z7449 u28 28),Z2035,Z2035⟩,Z3386,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5178 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 (R u89 Z1316 89) 90),Z6830,(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨(R u62 Z2368 62),Z7772,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3760⟩,⟨⟨(R u7 Z340 7),(R Z5445 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1752,Z6950,Z1752,Z1752⟩,Z2748,Z4115⟩,⟨⟨Z689,Z5661,Z689,Z689⟩,⟨(R u109 Z1905 109),Z7199,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u63 (R u57 Z3030 57) 63),Z4567⟩,⟨⟨Z973,Z6041,Z973,Z973⟩,⟨Z2173,(R Z7512 u28 28),Z2173,Z2173⟩,Z3489,Z5010⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5225 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6856,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,Z2458,Z3806⟩,⟨⟨(R u1 Z392 1),(R (R Z5474 u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1788,Z7031,Z1788,Z1788⟩,(R u126 Z2803 126),(R Z4199 u93 93)⟩,⟨⟨(R u7 Z720 7),Z5703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1954,Z7273,Z1954,Z1954⟩,(R u62 Z3193 62),Z4716⟩,⟨⟨Z1076,Z6740,Z1076,Z1076⟩,⟨Z2222,(R Z7590 u28 28),Z2222,Z2222⟩,Z3545,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5109 u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z6774,Z1129,Z1129⟩,⟨Z2254,Z7697,Z2254,Z2254⟩,Z3633⟩,⟨⟨Z295,Z5268,Z295,Z295⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z6888,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,Z2585,Z3873⟩,⟨⟨(R u12 Z548 12),(R Z5533 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1833,Z7084,Z1833,Z1833⟩,(R u120 (R u116 Z2905 116) 120),(R Z4363 u91 91)⟩,⟨⟨(R u32 (R u12 Z777 12) 32),Z5759,(R u32 (R u12 Z777 12) 32),(R u32 (R u12 Z777 12) 32)⟩,⟨(R u7 Z1996 7),(R Z7401 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341,Z4932⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5144 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),Z6802,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2323 109),(R Z7743 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3692⟩,⟨⟨(R u71 Z328 71),Z5308,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1723,Z6923,Z1723,Z1723⟩,(R u120 (R u116 Z2698 116) 120),Z3927⟩,⟨⟨Z652,(R (R Z5566 u93 93) u112 112),Z652,Z652⟩,⟨Z1862,Z7145,Z1862,Z1862⟩,(R u57 Z2939 57),(R Z4486 u112 112)⟩,⟨⟨Z919,Z5812,Z919,Z919⟩,⟨(R Z2053 u56 56),Z7457,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3427,(R Z4975 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5188 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6838,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u126 Z2391 126),Z7787,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3776⟩,⟨⟨(R u7 Z344 7),(R Z5450 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1757,Z6973,Z1757,Z1757⟩,(R (R Z2767 u113 113) u125 125),(R Z4146 u84 84)⟩,⟨⟨(R Z699 u94 94),Z5667,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1920,Z7229,Z1920,Z1920⟩,(R u57 Z3034 57),(R Z4650 u112 112)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6577,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7526 u28 28),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3505,Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5230 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6860,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2467,Z3824⟩,⟨⟨Z440,(R (R Z5488 u91 91) u112 112),Z440,Z440⟩,⟨Z1799,Z7044,Z1799,Z1799⟩,(R u126 (R u120 Z2812 120) 126),(R Z4226 u112 112)⟩,⟨⟨(R u71 Z733 71),Z5712,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1963,Z7295,Z1963,Z1963⟩,(R u126 Z3207 126),(R Z4909 u84 84)⟩,⟨⟨Z1082,Z6744,Z1082,Z1082⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7594 u28 28),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3575,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5127 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1139 7),(R Z6783 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u12 Z2258 12),Z7713,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3651⟩,⟨⟨(R u7 Z310 7),Z5273,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u1 Z1663 1),Z6892,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2611 u113 113) u122 122),Z3877⟩,⟨⟨(R u12 Z555 12),(R Z5538 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1844 u52 52),Z7100,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4380 u93 93)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5772 u112 112),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z2012 71),Z7419,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373,(R Z4955 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5152 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1183,Z6810,Z1183,Z1183⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7750 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3710⟩,⟨⟨(R u71 Z332 71),(R (R Z5422 u91 91) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1734,Z6928,Z1734,Z1734⟩,(R u120 (R u116 Z2709 116) 120),(R Z4067 u93 93)⟩,⟨⟨Z657,(R Z5573 u93 93),Z657,Z657⟩,⟨Z1871,Z7154,Z1871,Z1871⟩,(R u62 (R u57 Z2966 57) 62),Z4508⟩,⟨⟨Z940,(R Z5843 u112 112),Z940,Z940⟩,⟨(R u120 Z2072 120),Z7469,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3439,Z4993⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5212 u91 91),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z6843 u28 28),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u63 Z2407 63),Z7799,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3783⟩,⟨⟨(R u71 Z364 71),(R (R Z5457 u91 91) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1761,(R Z6992 u28 28),Z1761,Z1761⟩,(R u62 Z2777 62),(R (R Z4163 u84 84) u112 112)⟩,⟨⟨(R Z704 u94 94),Z5678,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1931,(R Z7252 u28 28),Z1931,Z1931⟩,(R (R Z3094 u28 28) u64 64),(R Z4657 u112 112)⟩,⟨⟨Z1032,Z6731,Z1032,Z1032⟩,⟨(R Z2188 u122 122),Z7557,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3512,(R Z5037 u112 112)⟩⟩,⟨⟨⟨Z267,Z5248,Z267,Z267⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6866,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R Z2479 u64 64),Z3835⟩,⟨⟨(R u90 Z485 90),(R Z5494 u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1815,Z7050,Z1815,Z1815⟩,(R u126 Z2818 126),Z4235⟩,⟨⟨(R u71 Z742 71),Z5720,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1973,Z7302,Z1973,Z1973⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4915 u84 84)⟩,⟨⟨Z1098,Z6751,Z1098,Z1098⟩,⟨Z2242,Z7613,Z2242,Z2242⟩,Z3591,(R (R Z5090 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5132 u84 84),Z35,Z35⟩,⟨(R u7 Z1148 7),Z6788,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2262 12),Z7729,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3663⟩,⟨⟨(R u71 Z319 71),(R Z5292 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u1 Z1674 1),Z6896,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2637 u52 52),Z3882⟩,⟨⟨(R u12 Z564 12),(R Z5545 u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1848,Z7109,Z1848,Z1848⟩,(R u120 (R u116 Z2917 116) 120),(R Z4400 u93 93)⟩,⟨⟨(R u1 Z823 1),Z5781,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2021 71),(R Z7445 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3380,(R Z4960 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z5172 u84 84) u112 112),Z88,Z88⟩,⟨(R Z1205 u56 56),Z6814,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2362 62),(R Z7763 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3754⟩,⟨⟨(R u7 Z336 7),(R (R Z5427 u91 91) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1744,Z6937,Z1744,Z1744⟩,Z2735,Z4086⟩,⟨⟨Z679,Z5653,Z679,Z679⟩,⟨(R u109 Z1899 109),(R Z7192 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z3020 57),Z4548⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),Z5858,(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨Z2141,(R Z7491 u28 28),Z2141,Z2141⟩,Z3451,Z5002⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5218 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1461,Z6848,Z1461,Z1461⟩,⟨(R u109 Z2438 109),Z7826,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3789⟩,⟨⟨(R u71 Z368 71),(R (R Z5466 u91 91) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1768,Z7003,Z1768,Z1768⟩,(R u62 Z2790 62),(R Z4184 u84 84)⟩,⟨⟨(R u7 Z713 7),Z5693,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1945,Z7261,Z1945,Z1945⟩,(R u116 Z3117 116),Z4675⟩,⟨⟨(R (R Z1070 u81 81) u93 93),Z6735,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨Z2198,(R Z7578 u28 28),Z2198,Z2198⟩,Z3525,Z5045⟩⟩,⟨⟨⟨Z271,Z5256,Z271,Z271⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z6875,(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,(R u57 Z2515 57),Z3859⟩,⟨⟨(R u12 Z496 12),(R Z5504 u91 91),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1819,Z7063,Z1819,Z1819⟩,(R u63 Z2843 63),(R Z4322 u91 91)⟩,⟨⟨(R u71 Z749 71),(R Z5734 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1981 7),Z7334,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319,(R Z4922 u91 91)⟩,⟨⟨Z1103,Z6757,Z1103,Z1103⟩,⟨(R u12 Z2246 12),Z7639,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3613,(R (R Z5096 u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22029 ok22029)
