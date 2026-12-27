import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s44008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 720662262378037388) (lf 1008923970718318603) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094009373) (lf 8486421108292781178934) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 7674566187574735667212) (lf 15101304989) (lf 15101304989))) (node (node (lf 352267) (lf 3539285) (lf 352267) (lf 352267)) (node (lf 1351717) (lf 8486322012608304431128) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 9150611997831264501844) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13134604255219358924836) (lf 7231979443291280621590) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 8412535038512355262492) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1103496271203270726) (lf 5436465227) (lf 5436465227)) (node (lf 7047094321) (lf 1071947978162110502) (lf 7047094321) (lf 7047094321))) (node (node (lf 7895918115861830975622) (lf 1116987274648551468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074931) (lf 8412679162496524402732) (lf 4094074931) (lf 4094074931)) (node (lf 52232641372183) (lf 8191075019440519381000) (lf 52232641372183) (lf 52232641372183)) (lf 210014640652382))) (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 10805829787) (lf 1117015860944044043) (lf 10805829787) (lf 10805829787)) (node (lf 17248428193) (lf 9150566945342316298294) (lf 17248428193) (lf 17248428193)) (node (lf 122610245099727) (lf 6493929535256949604372) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112711552835717) (lf 3473761) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369412773) (lf 7896161310237346398232) (lf 15369412773) (lf 15369412773)) (node (lf 1712327) (lf 9150621008329054142554) (lf 1712327) (lf 1712327)) (node (lf 108203214782563847118798886) (lf 7674755344256643710998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1220629) (lf 918817891967762443) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 8486457122796149047324) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 134706147213416) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 1071965570348154950) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 1008905279020367883) (lf 10268893333) (lf 10268893333)) (node (lf 4228309031) (lf 8412535051706494795828) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 7674728314962298044424) (lf 135804653068487) (lf 135804653068487)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3162431) (lf 4630814725) (lf 4630814725)) (node (lf 53328528744465) (lf 8264843990133075312664) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 999880488116797460) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 647215) (lf 3375473) (lf 647215) (lf 647215)) (node (lf 12282355879) (lf 8486511163792654336024) (lf 12282355879) (lf 12282355879)) (node (lf 13758980291) (lf 1103496267310956556) (lf 13758980291) (lf 13758980291)) (node (lf 8121032807) (lf 882790196339834906) (lf 8121032807) (lf 8121032807))) (node (node (lf 99516339658901) (lf 1116976278524854283) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 6715425585324827770924) (lf 12819226795) (lf 12819226795)) (node (lf 15101206673) (lf 8781316786604770230280) (lf 15101206673) (lf 15101206673)) (lf 2007221)) (node (node (lf 120407194837147) (lf 963870381587218443) (lf 120407194837147) (lf 120407194837147)) (node (lf 1107989974220161174) (lf 8486421107193269551156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711950549) (lf 5903624713299868942348) (lf 16711950549) (lf 16711950549)) (lf 3195157))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 15100813457) (lf 6862999526919656341528) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 8486529206778466173004) (lf 15369543875) (lf 15369543875)) (node (lf 6913024035) (lf 8781370837496880168982) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 10994520702000933650442) (lf 6715425576528734748700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920055308) (lf 1103503964831989786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1941733) (lf 8781587015776552484896) (lf 1941733) (lf 1941733))) (node (node (lf 47830836387863) (lf 1035913685262712860) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 9150404810258172526636) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 6125012661583527231496) (lf 14698569875) (lf 14698569875)) (lf 16577781943)) (node (node (lf 33537051025429) (lf 1116994971229945914) (lf 33537051025429) (lf 33537051025429)) (node (lf 11584834534455803985946) (lf 9150566944242804670516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287405265141786) (lf 6493929530858903093260) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391773)))) (node (node (node (node (lf 548869) (lf 3375405) (lf 548869) (lf 548869)) (node (lf 990879889489035404) (lf 1117010364392734806) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228309039) (lf 8265096208204882935862) (lf 4228309039) (lf 4228309039)) (node (lf 8265136760400524181660) (lf 738667311682322444) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 24740957888517) (lf 3490135) (lf 24740957888517) (lf 24740957888517)) (node (lf 10773132750418740527108) (lf 8043618169236979400728) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 8191210135125922136086) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 774702701744422919) (lf 1543675923) (lf 1543675923)) (node (lf 11068316686594672508940) (lf 7822257242551085383708) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5302214727) (lf 936859781019861066) (lf 5302214727) (lf 5302214727)) (node (lf 202317119488048) (lf 999892582744703018) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 1253401) (lf 837768490630152199) (lf 1253401) (lf 1253401)) (node (lf 4094074901) (lf 9150566939844758159404) (lf 4094074901) (lf 4094074901)) (node (lf 12618104422856248573974) (lf 7010510420318724866056) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1720439936224313406))) (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 10671579287) (lf 1117018059967332363) (lf 10671579287) (lf 10671579287)) (node (lf 140750240481440) (lf 8486529194683838267446) (lf 140750240481440) (lf 140750240481440)) (node (lf 1008928926708973726) (lf 8781325800401094754324) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 918828891648401540) (lf 3375461) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125905692565637) (lf 8486457120597125791768) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613961) (lf 9150621013826612281444) (lf 1613961) (lf 1613961)) (node (lf 135805726941383) (lf 8781587010278994346006) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46731190542357) (lf 963853892201398296) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8486466129995403804700) (lf 7449485359) (lf 7449485359)) (node (lf 8781650092566125297862) (lf 7453115184498247565320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023603)) (node (node (lf 88520954912905) (lf 1035926877187244043) (lf 88520954912905) (lf 88520954912905)) (node (lf 30239992635415) (lf 7822257255745224917044) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 891787499989942280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681))) (node (node (node (lf 13221568645) (lf 3309887) (lf 13221568645) (lf 13221568645)) (node (lf 10625756950164750401552) (lf 6641602569237720039448) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 9150593969139103825978) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 7305604289999667413014) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433745) (lf 3482023) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 9150620972045170425880) (lf 11879637157) (lf 11879637157)) (node (lf 14698537163) (lf 1103469879568367636) (lf 14698537163) (lf 14698537163)) (node (lf 16040960171) (lf 7305766425083811184672) (lf 16040960171) (lf 16040960171))) (node (node (lf 117110136316053) (lf 810733698323546123) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 7896017206044386557996) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 6124994647185017716744) (lf 6107603027) (lf 6107603027)) (lf 8121147479)) (node (node (lf 120407194820755) (lf 1026920779659116598) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120623157) (lf 8265096207105371308084) (lf 8120623157) (lf 8120623157)) (node (lf 16711852185) (lf 6493920523659648335884) (lf 16711852185) (lf 16711852185)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 2886000675) (lf 8043591147639215128600) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 8265105231896812109908) (lf 14295867589) (lf 14295867589)) (node (lf 15369789603) (lf 738672809240461334) (lf 15369789603) (lf 15369789603))) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (node (lf 12550774955) (lf 7896017197248293535772) (lf 12550774955) (lf 12550774955)) (node (lf 130305886871749) (lf 1103503965234642976) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 792723701350400036) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 810742494416699399) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 8412553061706957799468) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685304900) (lf 7305604282303086018568) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 8121147497)) (node (node (lf 10477894764999764770828) (lf 1117004866834595916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911276699) (lf 8486529193584326639668) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 7453160222693544607756) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)))) (node (node (node (node (lf 548875) (lf 3506477) (lf 548875) (lf 548875)) (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 8043744286519220420662) (lf 12819325103) (lf 12819325103)) (node (lf 6510338135) (lf 855760901994168332) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281699) (lf 9150422813661565763608) (lf 15369281699) (lf 15369281699)) (node (lf 14430101703) (lf 8486529212276024311894) (lf 14430101703) (lf 14430101703)) (node (lf 61029942616135) (lf 7674728322658879438870) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013707411) (lf 810731504870522904) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 134703731245130) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 999895881279586352) (lf 974931) (lf 974931))) (node (node (lf 18143619768329) (lf 954862082686615559) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 9150611975841031946284) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038151) (lf 747672311913824264) (lf 14967038151) (lf 14967038151)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3309881) (lf 1089541) (lf 1089541)) (node (lf 14966579351) (lf 6346382606463792283672) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 7896125300132025040954) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 738671709728833556) (lf 1843297) (lf 1843297))) (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (node (lf 56628540203047) (lf 8412679151501408124952) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1103503963624030216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846534) (lf 7010483408616565243930) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 83417800140907063963435012) (lf 1008889888475185176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 8486484144393913319452) (lf 4228243495) (lf 4228243495)) (node (lf 6510223377) (lf 5903624711100845686792) (lf 6510223377) (lf 6510223377)) (lf 1108019663920054450)) (node (node (lf 720660063086346376) (lf 837769590141796363) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 8412553066105004310580) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430150809) (lf 8781559980984648679432) (lf 14430150809) (lf 14430150809)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 15100813471) (lf 7822194189957278826520) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 8043735291414593568844) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 6125039690877872898070) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695879) (lf 3391859) (lf 1695879) (lf 1695879)) (node (lf 96768164659336) (lf 7527046286976412385308) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 134700107366420) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878251) (lf 8781505950983259668512) (lf 16040878251) (lf 16040878251))) (node (node (lf 117110136283269) (lf 837755296490422283) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369121227842879504) (lf 8486313016404165951532) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 7305586267904576503816) (lf 14430150867) (lf 14430150867)) (lf 974903)) (node (node (lf 981871590655615122) (lf 1116992771199516679) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 171531867439128) (lf 8043744285419708792884) (lf 171531867439128) (lf 171531867439128)) (node (lf 2039961) (lf 7453151215494289850380) (lf 2039961) (lf 2039961)) (lf 3490073))) (node (node (node (lf 1188963496369373188) (lf 3490125) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12013838499) (lf 9150395792063801491480) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 8265123246295321624660) (lf 14295801989) (lf 14295801989)) (node (lf 1859779) (lf 747680008495218710) (lf 1859779) (lf 1859779))) (node (node (lf 9731940489) (lf 3506557) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654370) (lf 8486313007608072929308) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886822541) (lf 1103490772168654896) (lf 130305886822541) (lf 130305886822541)) (node (lf 909391) (lf 765703203097755686) (lf 909391) (lf 909391))) (node (node (lf 118207768879251) (lf 819749693805658123) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 9150503889449974857772) (lf 12148170899) (lf 12148170899)) (node (lf 14295916693) (lf 6051252706886319079432) (lf 14295916693) (lf 14295916693)) (lf 2105589)) (node (node (lf 10478020867438799912972) (lf 1026937272333533268) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104466155454618) (lf 7822257256844736544822) (lf 104466155454618) (lf 104466155454618)) (node (lf 990912328639266970) (lf 6272586616372495335436) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 1026943867054456843) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 9150548930943806783542) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105784551419033653416149022) (lf 5903633724897170210836) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148121765) (lf 8265060162915189489688) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 8486511200076538052698) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365639) (lf 7674737329858134196246) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14161207443) (lf 819738698689216523) (lf 14161207443) (lf 14161207443)) (node (lf 1062946280693907620) (lf 9150503880653881835548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 1103512764549021776) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 999903577860980798) (lf 679987) (lf 679987))) (node (node (lf 1677893641) (lf 963869285364187188) (lf 1677893641) (lf 1677893641)) (node (lf 134152566636692) (lf 7822239241346715402292) (lf 134152566636692) (lf 134152566636692)) (node (lf 14430036119) (lf 7305766411889671651336) (lf 14430036119) (lf 14430036119)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793629) (lf 7526974227183351070744) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 8265096210403906191418) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 7305793440084505690132) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385035) (lf 3424615) (lf 385035) (lf 385035)) (node (lf 10847144912193109417990) (lf 8412697165899917639704) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113813212455107) (lf 1103466580496564236) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720617126) (lf 8191075029336124031002) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516339626131) (lf 1035911486239457304) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 7010429355525432049672) (lf 15101206735) (lf 15101206735)) (lf 958517)) (node (node (lf 85232590831888008332066826) (lf 954863185621057590) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 7896125296833490157620) (lf 135802505322647) (lf 135802505322647)) (node (lf 2040023) (lf 8781650052977196253192) (lf 2040023) (lf 2040023)) (lf 3244303))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (node (lf 15100813469) (lf 8412490000317058220056) (lf 15100813469) (lf 15100813469)) (node (lf 11953940561512599404548) (lf 8043744298613848326220) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 7453205264187376533526) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837191354318982) (lf 3408249) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11812520072) (lf 8264916049926136627228) (lf 11812520072) (lf 11812520072)) (node (lf 1495239061920104516) (lf 82471224672278) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857723248810) (lf 7674755349754201849888) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7822230218758660702340) (lf 963856091224653852) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450157) (lf 7896026213243641315372) (lf 1450157) (lf 1450157)) (node (lf 14698602707) (lf 675614717875765256) (lf 14698602707) (lf 14698602707)) (lf 16712130791)) (node (node (lf 1286173) (lf 954865384644313146) (lf 1286173) (lf 1286173)) (node (lf 34638576115739) (lf 9150548929844295155764) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 8781316788803793485836) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244315))) (node (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 15235080355) (lf 7896026202248525037592) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8412724220483030745172) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 7305703369191469744150) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715081) (lf 3408255) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 7822239228152575868956) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 134701986414640) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 8191246172719034187814) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 118208171532435) (lf 981879282806915083) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 8486457131592242069548) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7231844327605877866504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007261)) (node (node (lf 88521223348365) (lf 1117009264881107028) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 9150422830154240180278) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 8781343810401557757964) (lf 14832853197) (lf 14832853197)) (lf 3227943))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 90117) (lf 90117)) (node (lf 990879889489084564) (lf 1026938371845161046) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11658617006051033448476) (lf 9150503894947532996662) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 14832804045) (lf 8191075021639542636556) (lf 14832804045) (lf 14832804045))) (node (node (lf 614411) (lf 3359063) (lf 614411) (lf 614411)) (node (lf 55528894341157) (lf 9150404799263056248856) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 9150621005030519259220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260036) (lf 7305766419586253045782) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14027202705) (lf 126452897726475) (lf 14027202705) (lf 14027202705)) (node (lf 33538393350157) (lf 8486322014807327686684) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 999907976779907142) (lf 5436465223) (lf 5436465223)) (node (lf 202317522337872) (lf 792726999885283370) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 7896026202252887867526) (lf 1116987273641295883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187621) (lf 8486466138791496826924) (lf 3557187621) (lf 3557187621)) (node (lf 12618104422856248672326) (lf 720650714149552136) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 210014640652350))) (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 10805829783) (lf 1035953267681312868) (lf 10805829783) (lf 10805829783)) (node (lf 12752126112) (lf 8412724203990356328502) (lf 12752126112) (lf 12752126112)) (node (lf 122610245099679) (lf 7010438369321756573716) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369281669) (lf 8043735262827291246616) (lf 15369281669) (lf 15369281669)) (node (lf 14027382921) (lf 8486529217773582450784) (lf 14027382921) (lf 14027382921)) (node (lf 131407143526599) (lf 909809595080851478) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 29139004465171) (lf 954846692946640920) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 5460866824533992112136) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 999910174930747466) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 1026919677798285319) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309015) (lf 8486322028001467220020) (lf 4228309015) (lf 4228309015)) (node (lf 122609976533143) (lf 882780300735184904) (lf 122609976533143) (lf 122609976533143)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (node (lf 10625473221738958618640) (lf 8412417942723020161048) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235342531) (lf 9150566947541339553850) (lf 15235342531) (lf 15235342531)) (node (lf 15101321425) (lf 8781650059574266019860) (lf 15101321425) (lf 15101321425))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 14698520779) (lf 999876090942701580) (lf 14698520779) (lf 14698520779)) (node (lf 8121032805) (lf 999883786651680794) (lf 8121032805) (lf 8121032805))) (node (node (lf 117108525703317) (lf 774704900767711239) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 6862999537914772619308) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 5682272789415183171592) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023543)) (node (node (lf 102814874558611) (lf 981884783385329718) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107986125593821334) (lf 9150503893848021368884) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101239449) (lf 6051198665889813790732) (lf 15101239449) (lf 15101239449)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3162443) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 7527082313574408159256) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 117111747289283) (lf 9150611993433217990732) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 6272631657866327261206) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 6862999529118679597084) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 1103490771094913056) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 999887085186564128) (lf 1941709) (lf 1941709))) (node (node (lf 47832447000599) (lf 1035913683047514123) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 7822257251347178405932) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 6272586614173472079880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577650871)) (node (node (lf 33537051025421) (lf 1116994970222805003) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584825526706189451290) (lf 8412724202890844700724) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510733373595) (lf 7010438364923710062604) (lf 121510733373595) (lf 121510733373595)) (lf 3440925)))) (node (node (node (node (lf 548871) (lf 3391789) (lf 548871) (lf 548871)) (node (lf 1302559) (lf 1117010363385823243) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 8412670160794827784246) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348927598900822020) (lf 8264979098121896673304) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893165251) (lf 8412724221582542372950) (lf 13893165251) (lf 13893165251)) (node (lf 1099008066820014244) (lf 855766399552307222) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1812127763) (lf 774702707851493400) (lf 1812127763) (lf 1812127763)) (node (lf 11068316684945203691532) (lf 8264979100320919928860) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989323) (lf 1103496271471706186) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 855780693203468336) (lf 974965) (lf 974965))) (node (node (lf 18143619768341) (lf 837768490630152203) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 8412724198492798189612) (lf 3557072917) (lf 3557072917)) (node (lf 14967038163) (lf 7305658325498614562824) (lf 14967038163) (lf 14967038163)) (lf 2105593))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 12819095707) (lf 1117019159478976519) (lf 12819095707) (lf 12819095707)) (node (lf 17181311136) (lf 9150611981338590085174) (lf 17181311136) (lf 17181311136)) (node (lf 1008928926708908190) (lf 6493974571253223391252) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 918828892453732493) (lf 3391845) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 125906229436549) (lf 9150539907251877609496) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712265) (lf 1103478674856214536) (lf 1712265) (lf 1712265)) (node (lf 135805726941351) (lf 999881587628425238) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801155093) (lf 963853888912556043) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 9150548916650155622428) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 7674476113383164837896) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 10805780629) (lf 1116991671687872519) (lf 10805780629) (lf 10805780629)) (node (lf 34638307581975) (lf 7896044232040197341236) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 8781541966586139164680) (lf 15101255893) (lf 15101255893)) (lf 3293449))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 6715389545532692463640) (lf 88521357631641) (lf 88521357631641)) (node (lf 1613893) (lf 8486529196882861523002) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 7453178242589612261398) (lf 15101305041) (lf 15101305041))) (node (node (lf 1695889) (lf 3506545) (lf 1695889) (lf 1695889)) (node (lf 11208532105) (lf 6641602571436743295004) (lf 11208532105) (lf 11208532105)) (node (lf 14698504387) (lf 1103472078591655956) (lf 14698504387) (lf 14698504387)) (node (lf 15906660523) (lf 7453340377673756033056) (lf 15906660523) (lf 15906660523))) (node (node (lf 99516339626117) (lf 819740903148535836) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 8043591158634331406380) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 6272568599774962565128) (lf 6107619411) (lf 6107619411)) (lf 8121147447)) (node (node (lf 120409073901723) (lf 1026920777309929483) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120623129) (lf 8412670159695316156468) (lf 8120623129) (lf 8120623129)) (node (lf 2040033) (lf 7010429357724455305228) (lf 2040033) (lf 2040033)) (lf 3293463))) (node (node (node (lf 9739988966106397196292) (lf 3391821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422871587) (lf 8264952076524132401176) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 8412679184486756958292) (lf 15369609413) (lf 15369609413)) (node (lf 1892579) (lf 8781388851895389683734) (lf 1892579) (lf 1892579))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 11745452195) (lf 8043591149838238384156) (lf 11745452195) (lf 11745452195)) (node (lf 112713566560397) (lf 1103496268921569316) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 936838889426518052) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517546408279848181766) (lf 810742499986800684) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8486340038001930223660) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304852) (lf 7453178234893030866952) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1693419988264583272)) (node (node (lf 10478020867438799962132) (lf 1117004865827602443) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105015911211163) (lf 9150611980239078457396) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 7674521151578461880332) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211553)))) (node (node (node (node (lf 286739) (lf 3522861) (lf 286739) (lf 286739)) (node (lf 6375612447) (lf 1117012563415990362) (lf 6375612447) (lf 6375612447)) (node (lf 12819325087) (lf 8265105215404137693238) (lf 12819325087) (lf 12819325087)) (node (lf 6510338127) (lf 882782499758440460) (lf 6510338127) (lf 6510338127))) (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517413499043) (lf 7822338305145354944536) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503843527) (lf 9150611998930776129622) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616103) (lf 8191237156723686408214) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161191059) (lf 810731499300257803) (lf 14161191059) (lf 14161191059)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 999913474338046032) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 1071953475720249392) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 954862086109429812) (lf 2214797335) (lf 2214797335)) (node (lf 134152566751396) (lf 9150620983040286703660) (lf 134152566751396) (lf 134152566751396)) (node (lf 16577716439) (lf 8781397851398063046664) (lf 16577716439) (lf 16577716439)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 14966841503) (lf 6641530511643681980440) (lf 14966841503) (lf 14966841503)) (node (lf 6644342851) (lf 8486421110491804434490) (lf 6644342851) (lf 6644342851)) (node (lf 53332689952801) (lf 8191102047635353419796) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385041) (lf 3539301) (lf 385041) (lf 385041)) (node (lf 10846928735012479320070) (lf 8486466127796380549144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175202411205714526218) (lf 134699302060040) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108016365720846502) (lf 7305631313796454940698) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321931657363) (lf 1008889885857349643) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 9150566931048665137180) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 6051198663690790535176) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 991349)) (node (node (lf 1269787) (lf 918834388602028086) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 8486340042399976734772) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843415) (lf 936823496263729160) (lf 1843415) (lf 1843415)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 88521223381137) (lf 7895981166252251250712) (lf 88521223381137) (lf 88521223381137)) (node (lf 46734412128261) (lf 8412670172889455689804) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345375905) (lf 7010483406417541988374) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1433759) (lf 3424627) (lf 1433759) (lf 1433759)) (node (lf 11812520100) (lf 7822194192156302082076) (lf 11812520100) (lf 11812520100)) (node (lf 44535388921869) (lf 747680009367633942) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 882793494874718240) (lf 16040681643) (lf 16040681643))) (node (node (lf 6641530511650192507012) (lf 954848888546885639) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 9150395803058917769260) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 7453160220494521352200) (lf 14698586323) (lf 14698586323)) (lf 7986798679)) (node (node (lf 981886983952629915) (lf 1116992772206690358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 171531867422744) (lf 8265105214304626065460) (lf 171531867422744) (lf 171531867422744)) (node (lf 1117015867253227672) (lf 7674512144379207122956) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3522841))) (node (node (node (lf 1188963496839159814) (lf 3244369) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15235063971) (lf 6863008534118911098904) (lf 15235063971) (lf 15235063971)) (node (lf 15369543813) (lf 8412697198885266473044) (lf 15369543813) (lf 15369543813)) (node (lf 1859747) (lf 8781397859094644441110) (lf 1859747) (lf 1859747))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1103492971191943216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909359) (lf 7305766428382346068006) (lf 909359) (lf 909359))) (node (node (lf 100615985504407) (lf 837764092583575563) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 7896161321232462676012) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 6125039683181291503624) (lf 14832804037) (lf 14832804037)) (lf 2105581)) (node (node (lf 88521223397525) (lf 1026937269984591883) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 8043618185729653817398) (lf 104466155389082) (lf 104466155389082)) (node (lf 999919527894007962) (lf 6493947545257412608012) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 4228112407) (lf 1035951068658057312) (lf 4228112407) (lf 4228112407)) (node (lf 12819243169) (lf 8265123229802647207990) (lf 12819243169) (lf 12819243169)) (node (lf 123710025195735) (lf 6051207677487115059220) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611185285) (lf 8412634115505134338072) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489704943750) (lf 9150593986731289870426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65428391780423) (lf 8191246163922941165590) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 12013756563) (lf 837753097467133959) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693907596) (lf 8043735265026314502172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 122053643272286) (lf 16040730831) (lf 16040730831)) (node (lf 13651122103079349665842) (lf 8781650085962545086532) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214797321) (lf 963869282075574283) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 7674701293364533772296) (lf 16577650839) (lf 16577650839)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3506491) (lf 2483134469) (lf 2483134469)) (node (lf 53328528793625) (lf 7822122132363240767512) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161584323) (lf 8486457139288823463994) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 7674737328758622568468) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647179) (lf 3457383) (lf 647179) (lf 647179)) (node (lf 88859811120685952352403462) (lf 8486484142194890063896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 720652914045222924) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 720660609754202138) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 1035911484024225803) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 15101206733) (lf 7305577260705321746440) (lf 15101206733) (lf 15101206733)) (lf 2040053)) (node (node (lf 85232590957989897410068490) (lf 954863182198259723) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135801968320663) (lf 8043699249423435006004) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761433) (lf 1071931485487693832) (lf 1761433) (lf 1761433)) (lf 3260687))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 10805780625) (lf 8486276976612030644248) (lf 10805780625) (lf 10805780625)) (node (lf 11953940565911115702276) (lf 8412679180088710447180) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6778806339) (lf 7674566193072293806102) (lf 6778806339) (lf 6778806339))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 11812503688) (lf 8412490002516081475612) (lf 11812503688) (lf 11812503688)) (node (lf 12248998395249496195084) (lf 134700241584150) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857723052202) (lf 909815092638990368) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7822230220957683957892) (lf 1008892084880637959) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 8043600165833586163756) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 8781325793804024987656) (lf 14430134467) (lf 14430134467)) (lf 16712130775)) (node (node (lf 18143888236565) (lf 963872583899070522) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8265123228703135580212) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 5903633720499123699724) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293467))) (node (node (node (lf 1253513) (lf 3424597) (lf 1253513) (lf 1253513)) (node (lf 12013887651) (lf 8043600154838469885976) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 8486511196778003169364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604255219359170628) (lf 7453277321781414592534) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 7896026204447548293148) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 936853183950094398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 936839988938145830) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782145171) (lf 1008900880973791243) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 7305631303900850290696) (lf 1761367) (lf 1761367)) (lf 1941725)) (node (node (lf 121506840682645) (lf 1117009263874179083) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 7822338321638029361206) (lf 4094124061) (lf 4094124061)) (node (lf 14832853149) (lf 7010483400919983849484) (lf 14832853149) (lf 14832853149)) (lf 3260711))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 155653) (lf 155653)) (node (lf 990879889489084556) (lf 1035945571099918422) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564735) (lf 7896161326730020814902) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 720652913172807692) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3408215) (lf 1155085) (lf 1155085)) (node (lf 55528357404677) (lf 7822257240352062128152) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736550504384708614) (lf 8412697199984778100822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820260004) (lf 7453340372176197894166) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7674638256168252833928) (lf 702645113813434392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33538124849165) (lf 9150404801462079504412) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 1103503967784779846) (lf 6376005711) (lf 6376005711)) (node (lf 202317522337840) (lf 855777394668585002) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 7896026205551489900678) (lf 819754097288069172) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3557187605) (lf 9150548925446248644652) (lf 3557187605) (lf 3557187605)) (node (lf 12618104422856248672278) (lf 8781370829800298774536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 210014640521278))) (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 12819112095) (lf 1035953265466703883) (lf 12819112095) (lf 12819112095)) (node (lf 17181425840) (lf 8486511180285328752694) (lf 17181425840) (lf 17181425840)) (node (lf 1008928926708973774) (lf 7674521155976508391444) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 774704907479523460) (lf 3514795) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 99517413499013) (lf 8265096191712208519192) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630345) (lf 9150612004428334268512) (lf 1630345) (lf 1630345)) (node (lf 131407143526567) (lf 8781559988681230073878) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 46732801122323) (lf 954846689523597323) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 8265105201110486532124) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 5534653800828964536328) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 999913473465630800) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 1026919677798285323) (lf 10805780631) (lf 10805780631)) (node (lf 3691307031) (lf 9150404814656219037748) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 7674737322161552801800) (lf 135804653068439) (lf 135804653068439)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884652056) (lf 8486204919017992585240) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14161633475) (lf 8412724206189379584058) (lf 14161633475) (lf 14161633475)) (node (lf 15101321377) (lf 5903651740395191353366) (lf 15101321377) (lf 15101321377))) (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 15503646887) (lf 8486529178191163850776) (lf 15503646887) (lf 15503646887)) (node (lf 120410416439491) (lf 1103503963892465676) (lf 120410416439491) (lf 120410416439491)) (node (lf 1621361843598311524) (lf 7674593220167616217120) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 99516071190661) (lf 774704900767711243) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226791) (lf 7527082324569524437036) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (lf 991351)) (node (node (lf 120407060603027) (lf 1008906381149601846) (lf 120407060603027) (lf 120407060603027)) (node (lf 1107989974220062870) (lf 7896161325630509187124) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2040021) (lf 6124985642184786214924) (lf 2040021) (lf 2040021)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3195211) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 7822230218754297856024) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9150621000632472748108) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 6493992586751244533782) (lf 1876195) (lf 1876195))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 11745468587) (lf 7527082315773431414812) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323595) (lf 936836691275677728) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941677) (lf 8191102056431446442020) (lf 1941677) (lf 1941677))) (node (node (lf 84022336846697872777953286) (lf 1116978478555529244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 7896044227642150830124) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 7010456377123196321800) (lf 1744981) (lf 1744981)) (lf 1117028512710705334)) (node (node (lf 33537319477269) (lf 1026932871938015243) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584834533905444192282) (lf 8486511179185817124916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066955) (lf 7231799293808627335180) (lf 122610245066955) (lf 122610245066955)) (lf 3490077)))) (node (node (node (node (lf 155659) (lf 3440941) (lf 155659) (lf 155659)) (node (lf 2214846491) (lf 1008926172358901850) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 8486457137089800208438) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690034775) (lf 765688909446594572) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 8412553050711841521688) (lf 11611185315) (lf 11611185315)) (node (lf 14430036163) (lf 8486511197877514797142) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 8781505945485701529622) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 774702701744422923) (lf 10134659219) (lf 10134659219)) (node (lf 11068316686594672459788) (lf 8412553052910864777244) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 7449731147) (lf 999910175803162698) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 882802290967740464) (lf 958547) (lf 958547))) (node (node (lf 13745439023113) (lf 918833289090400308) (lf 13745439023113) (lf 13745439023113)) (node (lf 33538661720085) (lf 9150593961442522431532) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 7674593206973476683784) (lf 14430134471) (lf 14430134471)) (lf 2105569))) (node (node (node (lf 1597603) (lf 3227961) (lf 1597603) (lf 1597603)) (node (lf 14966579355) (lf 1117019160485757030) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 9150620988537844842550) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 720657311219318804) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 918828892453707908) (lf 3424613) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412526040113556504708) (lf 8043744270026546003992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362498449544) (lf 1103496267042521096) (lf 114362498449544) (lf 114362498449544)) (node (lf 131407143297191) (lf 8781650060673777647638) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004465157) (lf 981868290710913048) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228243499) (lf 8265123215508996046876) (lf 4228243499) (lf 4228243499)) (node (lf 6510223439) (lf 630578721601978376) (lf 6510223439) (lf 6510223439)) (lf 1859763)) (node (node (lf 10268876937) (lf 1116991672695062580) (lf 10268876937) (lf 10268876937)) (node (lf 93696104730988573316399126) (lf 8043618184630142189620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761493) (lf 7674755336560062316552) (lf 1761493) (lf 1761493)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 10805829789) (lf 6862963498122637312024) (lf 10805829789) (lf 10805829789)) (node (lf 46734412128323) (lf 9150611983537613340730) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101304993) (lf 8191048005539336503318) (lf 15101304993) (lf 15101304993))) (node (node (lf 1302663) (lf 3539313) (lf 1302663) (lf 1302663)) (node (lf 11879637129) (lf 6715389547731715719196) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 1103475377126588436) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906463915) (lf 7674701306558673305632) (lf 15906463915) (lf 15906463915))) (node (node (lf 117108525670533) (lf 819740897712504843) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719405) (lf 8264952087519248678956) (lf 3288719405) (lf 3288719405)) (node (lf 5839151171) (lf 7010438362724686807048) (lf 5839151171) (lf 5839151171)) (lf 974951)) (node (node (lf 120409073868947) (lf 1035927978913873974) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120606745) (lf 8486457135990288580660) (lf 8120606745) (lf 8120606745)) (node (lf 1843353) (lf 7231790286609372577804) (lf 1843353) (lf 1843353)) (lf 3326231))) (node (node (node (lf 9739988966106397196292) (lf 3440973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532131) (lf 8412526029114077249560) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 8486466160781729382484) (lf 13758931077) (lf 13758931077)) (node (lf 15504007363) (lf 7305658333195195957270) (lf 15504007363) (lf 15504007363))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 12550791339) (lf 8264952078723155656732) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871693) (lf 1103503965503078436) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 999889284209819684) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 810742494416699403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 9150422824656682041388) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 7674539163777948139528) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140754200477940)) (node (node (lf 10478020867438799962124) (lf 963886877550231636) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 102816351084699) (lf 9150620987438333214772) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 675616916899020812) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 2080595991) (lf 1117012562409111563) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 8412679167994082541622) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 936825695286984716) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787525) (lf 3539291) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692565667) (lf 7896125281440327368728) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503909063) (lf 9150621006130030886998) (lf 15503909063) (lf 15503909063)) (node (lf 65427989127239) (lf 882787997316579350) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10403111059) (lf 819738698689216519) (lf 10403111059) (lf 10403111059)) (node (lf 97318390243469) (lf 8412634117704157593628) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 1103503968455868496) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 891817186803892286) (lf 811091) (lf 811091))) (node (node (lf 1677910025) (lf 954862082686615563) (lf 1677910025) (lf 1677910025)) (node (lf 134152566751380) (lf 6863008549512073887796) (lf 134152566751380) (lf 134152566751380)) (node (lf 14967038103) (lf 7674611221371986198536) (lf 14967038103) (lf 14967038103)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 6715317487938654404632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 9150503897146556252218) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 747678908983590932) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (node (lf 10847144907794593103878) (lf 9150548914451132366872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500821782538) (lf 666609718516678668) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1071983720075411622) (lf 7453205266386399789082) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 99516071190675) (lf 1026904286984699928) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 14027448525) (lf 6124985639985762959368) (lf 14027448525) (lf 14027448525)) (lf 958565)) (node (node (lf 50031738724379) (lf 918834384642424843) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642742935) (lf 9150422829054728552500) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950551) (lf 8781587002582412951560) (lf 16711950551) (lf 16711950551)) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 10805813401) (lf 8043555118842196099096) (lf 10805813401) (lf 10805813401)) (node (lf 55531042021381) (lf 8486457149184428113996) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005126304) (lf 7231844335302459260950) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 96768164659336) (lf 7895981168451274506268) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 936831193717538838) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 7453376406470775062560) (lf 15235375275) (lf 15235375275))) (node (node (lf 7822122132367603810436) (lf 954848891969896476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 6863008545114027376684) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 7674521149379438624776) (lf 14295916739) (lf 14295916739)) (lf 7986798647)) (node (node (lf 981886983818403986) (lf 1116992771199516683) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 8412679166894570913844) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 3162395))) (node (node (node (lf 10268778629) (lf 3342673) (lf 10268778629) (lf 10268778629)) (node (lf 11476983971) (lf 7527091320773662916632) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 8486484175180238897236) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 6494019608349008805910) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 6863008536317934354460) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 1103496269726875696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 8191210143922015158310) (lf 16040911055) (lf 16040911055))) (node (node (lf 118209782161559) (lf 918828887084204043) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 8043735273822407524396) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 6272613635771236352008) (lf 14832803989) (lf 14832803989)) (lf 2105565)) (node (node (lf 88521223397517) (lf 1035944471588290644) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 8264979114614571089974) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305051) (lf 7453178237092054122508) (lf 15101305051) (lf 15101305051)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 6375596055) (lf 1035951066443415563) (lf 6375596055) (lf 6375596055)) (node (lf 17248542897) (lf 8412697182392592056374) (lf 17248542897) (lf 17248542897)) (node (lf 123710025195727) (lf 6124994653782087483412) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95118293049477) (lf 3408225) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369347237) (lf 8486421091800106762264) (lf 15369347237) (lf 15369347237)) (node (lf 14027382981) (lf 8486529214475047567450) (lf 14027382981) (lf 14027382981)) (node (lf 61029808136231) (lf 891795196571336726) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 837753102634795032) (lf 14161240211) (lf 14161240211)) (node (lf 1062944631225090188) (lf 8265096193911231774748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 134705073422430) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 999907975907491910) (lf 2023669) (lf 2023669))) (node (node (lf 10330320810210796666888) (lf 981883680853491723) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4228309043) (lf 8043600170231632674868) (lf 4228309043) (lf 4228309043)) (node (lf 122609976631495) (lf 855758702970912776) (lf 122609976631495) (lf 122609976631495)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3522875) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777241) (lf 7895909108658213191704) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 9150539925943575281722) (lf 15235326147) (lf 15235326147)) (node (lf 193520556703776) (lf 891794097059708948) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 385055) (lf 3309929) (lf 385055) (lf 385055)) (node (lf 12282290339) (lf 9150566928849641881624) (lf 12282290339) (lf 12282290339)) (node (lf 13893214411) (lf 1103475376589717516) (lf 13893214411) (lf 13893214411)) (node (lf 7047274597) (lf 8781370839695903424538) (lf 7047274597) (lf 7047274597))) (node (node (lf 117110136283283) (lf 1116976278524854279) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 14027432081) (lf 7674512142180183867400) (lf 14027432081) (lf 14027432081)) (lf 2007269)) (node (node (lf 87421711769747) (lf 963870381587218439) (lf 87421711769747) (lf 87421711769747)) (node (lf 855784546461073558) (lf 8265060178308352278580) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711868569) (lf 5534689831825006821388) (lf 16711868569) (lf 16711868569)) (lf 3293455))) (node (node (node (lf 319495) (lf 3260743) (lf 319495) (lf 319495)) (node (lf 123705863905425) (lf 9150359763266782461976) (lf 123705863905425) (lf 123705863905425)) (node (lf 13758931139) (lf 9150566957436944203852) (lf 13758931139) (lf 13758931139)) (node (lf 6778806307) (lf 8191075027137100775446) (lf 6778806307) (lf 6778806307))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 1400875) (lf 8486276978811053899804) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 1103486372645683226) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129757540335786) (lf 8781559994178788212768) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 7822230220957885309060) (lf 1008892084880637963) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450129) (lf 8264961094718503436332) (lf 1450129) (lf 1450129)) (node (lf 14430134419) (lf 5903651732698609958920) (lf 14430134419) (lf 14430134419)) (lf 16712130743)) (node (node (lf 18143888236557) (lf 1008908580172857402) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455804051498) (lf 8412697181293080428596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558297154224209946) (lf 6051207673089068548108) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326235))) (node (node (node (lf 106507) (lf 3473749) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 8264961083723387158552) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 13134604255219359170596) (lf 792716004769005590) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (node (lf 33538124898317) (lf 8043600157037493141532) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 999906877268279364) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 999890383721447462) (lf 7449944113) (lf 7449944113))) (node (node (lf 118209782210711) (lf 1026915279751708683) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 8043744281021662281772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641470535) (lf 7453205256490795139080) (lf 52232641470535) (lf 52232641470535)) (lf 140753864851676)) (node (node (lf 121506840682637) (lf 981902375571374166) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094074925) (lf 7896125297933001785398) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 7305631306099873546252) (lf 15101305045) (lf 15101305045)) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 990878240020267148) (lf 1035945568885194763) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228341815) (lf 8043735279319965663286) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 8781370831999322030092) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894275589) (lf 7896044216647034552344) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504854511622) (lf 8486484176279750525014) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099004218327990436) (lf 7674701301061115166742) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1204243) (lf 702645106632753163) (lf 1204243) (lf 1204243)) (node (lf 11068316686594672508964) (lf 7527109337371195686940) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7449747535) (lf 134703462809670) (lf 7449747535) (lf 7449747535)) (node (lf 202317522141232) (lf 8191246174918057443370) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 7896026205551422750854) (lf 819754091852234763) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074917) (lf 8265123224305089069100) (lf 4094074917) (lf 4094074917)) (node (lf 12618104419007622332438) (lf 7674584199774221926408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 210014103650366))) (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 14966595743) (lf 1117018060974129252) (lf 14966595743) (lf 14966595743)) (node (lf 17181425824) (lf 9150593966940080570422) (lf 17181425824) (lf 17181425824)) (node (lf 8265145767599913156766) (lf 675621314945531924) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 918820095555379332) (lf 3539297) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125906229502117) (lf 8412670144302153367576) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712325) (lf 9150621011627589025888) (lf 1712325) (lf 1712325)) (node (lf 127008828350631) (lf 936831192845123606) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 29139004497941) (lf 963853888912556039) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 8412679153700431380508) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7231754255613330292744) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 1071978764487688286) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 1035926879402246196) (lf 10268893321) (lf 10268893321)) (node (lf 7986405399) (lf 7527109350565335220276) (lf 7986405399) (lf 7986405399)) (node (lf 135804116066455) (lf 8191246156226359771144) (lf 135804116066455) (lf 135804116066455)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 10625756950164884619280) (lf 9150287705672744402968) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235375299) (lf 8486511182484352008250) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 7010456384819777716246) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1302673) (lf 3457393) (lf 1302673) (lf 1302673)) (node (lf 8486322024707295297670) (lf 9150611964845915668504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 134699570495500) (lf 13893198019) (lf 13893198019)) (node (lf 16040960203) (lf 7674611234566125731872) (lf 16040960203) (lf 16040960203))) (node (node (lf 117108257235077) (lf 810733703893778460) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452263) (lf 7822230229749414133804) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 6051207670890045292552) (lf 5839167571) (lf 5839167571)) (lf 8121147495)) (node (node (lf 120409073885339) (lf 1008906378532012043) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691421721) (lf 8043735278220454035508) (lf 3691421721) (lf 3691421721)) (node (lf 1745049) (lf 6272559594774731063308) (lf 1745049) (lf 1745049)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (node (lf 2885984291) (lf 7896017195049270280216) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 8043744303011894837332) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 8191093041535610290198) (lf 15369789635) (lf 15369789635))) (node (node (lf 3288473609) (lf 3375485) (lf 3288473609) (lf 3288473609)) (node (lf 11611234467) (lf 7822230220953321111580) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 999887086058979360) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 765702103586127908) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517438318590189256710) (lf 1116978477548142603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 8264979109117012951084) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 7231817306008113594376) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 33537319477261) (lf 1035940071326973963) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911276715) (lf 9150593965840568942644) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 7305586270103599759372) (lf 122610245001371) (lf 122610245001371)) (lf 3522845)))) (node (node (node (node (lf 286731) (lf 3457325) (lf 286731) (lf 286731)) (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 12819325111) (lf 9150539923744552026166) (lf 12819325111) (lf 12819325111)) (node (lf 6510338139) (lf 792710507210866700) (lf 6510338139) (lf 6510338139))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056227) (lf 8486340027006813945880) (lf 12148056227) (lf 12148056227)) (node (lf 15503777987) (lf 9150593984532266614870) (lf 15503777987) (lf 15503777987)) (node (lf 57731273482311) (lf 7453367393773962166294) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10403094675) (lf 810731499300257799) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292645) (lf 8486340029205837201436) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1103503968053215306) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 8191291214212866113584) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 918833285130780683) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 8486529189186280128556) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134423) (lf 8191102041038283653128) (lf 14430134423) (lf 14430134423)) (lf 3162371))) (node (node (node (lf 873787397950718084) (lf 3277113) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819095703) (lf 1117019159478976523) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 7822338323837052616762) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 6125057704176870785044) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 139275) (lf 3457381) (lf 139275) (lf 139275)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 999873891919446024) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 1071939182069088278) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801187861) (lf 981868287690473483) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 8412697168098940895260) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 5534689829625983565832) (lf 6510223437) (lf 6510223437)) (lf 1728691)) (node (node (lf 10805780617) (lf 1116991671687872523) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841255) (lf 8264979113515059462196) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711868629) (lf 909801898499457032) (lf 16711868629) (lf 16711868629)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 10805829785) (lf 7527046284777389129752) (lf 10805829785) (lf 10805829785)) (node (lf 55531042021443) (lf 9150620990736868098106) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890896033) (lf 8781343815899115896854) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433735) (lf 3359091) (lf 1433735) (lf 1433735)) (node (lf 11879620745) (lf 6862963500321660567580) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 1103478675661520916) (lf 1679437) (lf 1679437)) (node (lf 16040878283) (lf 855771897110446112) (lf 16040878283) (lf 16040878283))) (node (node (lf 117110136348821) (lf 837755296490422279) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288702993) (lf 8412526040109193527340) (lf 3288702993) (lf 3288702993)) (node (lf 5839151123) (lf 7231799291609604079624) (lf 5839151123) (lf 5839151123)) (lf 974935)) (node (node (lf 837756402579759250) (lf 1035927976698888203) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 171527438237720) (lf 9150539922645040398388) (lf 171527438237720) (lf 171527438237720)) (node (lf 16711950489) (lf 7305577262904345001996) (lf 16711950489) (lf 16711950489)) (lf 3375385))) (node (node (node (lf 1188959098322862084) (lf 3457357) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11476967587) (lf 8486313005409049673752) (lf 11476967587) (lf 11476967587)) (node (lf 15369674949) (lf 9150548947436481200212) (lf 15369674949) (lf 15369674949)) (node (lf 15504007331) (lf 8191102048734865047574) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 12550758563) (lf 8412526031313100505116) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 1103503965637296166) (lf 130306155323533) (lf 130306155323533)) (node (lf 909415) (lf 8781650068370359042084) (lf 909415) (lf 909415))) (node (node (lf 100615582834835) (lf 819749699241558060) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 7896125292435443646508) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650685190164) (lf 693629116385280008) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 25502318652)) (node (node (lf 10478020865789331144716) (lf 1008922871206674443) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104466155454634) (lf 7527109351664846848054) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253801626) (lf 8781325796003048243212) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3211569) (lf 548899) (lf 548899)) (node (lf 4228112411) (lf 1026943869403299936) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 8486466144289054965814) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 999876090070286348) (lf 6376087639) (lf 6376087639))) (node (node (lf 95118293082253) (lf 3277151) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436579) (lf 8043699234030272217112) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 8412724223781565628506) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 8781532967083465801750) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013723795) (lf 819738704125280280) (lf 12013723795) (lf 12013723795)) (node (lf 130304007577741) (lf 8486421093999130017820) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 134704133898320) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 936853183077679166) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 963869282075574279) (lf 2214797333) (lf 2214797333)) (node (lf 1098977826827436180) (lf 7527091336166825705524) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577650887) (lf 765686710423339016) (lf 16577650887) (lf 16577650887)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 1318945) (lf 6862891440528599253016) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 7896161328929044070458) (lf 13356277955) (lf 13356277955)) (node (lf 193520556818464) (lf 855765300040679444) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 253963) (lf 3408231) (lf 253963) (lf 253963)) (node (lf 10847144912192639614982) (lf 8265123213309972791320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 1103463281961631756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108012517094375590) (lf 7674566195271317061658) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 117108257235091) (lf 1026904284635267083) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 6272559592575707807752) (lf 123709085573325) (lf 123709085573325)) (lf 958549)) (node (node (lf 85231410240267290920763402) (lf 954863182198259719) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101255833) (lf 999873891047030792) (lf 15101255833) (lf 15101255833)) (lf 3211535))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 8264916047727113371672) (lf 10805813393) (lf 10805813393)) (node (lf 11953868503918561476612) (lf 9150539935839179931724) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 7305631311597431685142) (lf 1859683) (lf 1859683))) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 11141415048) (lf 8043555121041219354652) (lf 11141415048) (lf 11141415048)) (node (lf 44535388872717) (lf 1103503964563554326) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248842) (lf 7674737335355692335136) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7822230220957885309074) (lf 954848888546885643) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450159) (lf 7822239236948668891180) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 8191029983444245594120) (lf 14295916691) (lf 14295916691)) (lf 7986667575)) (node (node (lf 981886983952621714) (lf 918836583665713163) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638710399003) (lf 8486466143189543338036) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 666609717644263436) (lf 52232909840411) (lf 52232909840411)) (lf 3195163))) (node (node (node (lf 1122437) (lf 3375445) (lf 1122437) (lf 1122437)) (node (lf 12013854883) (lf 7822239225953552613400) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139264581) (lf 7231916392896497319958) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 33538393350187) (lf 7527091322972686172188) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707800064226900869260) (lf 999895882152001584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 855775195645329446) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 954857684640038923) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 7010483398720960593928) (lf 14295802005) (lf 14295802005)) (lf 2007277)) (node (node (lf 86322065875085) (lf 1035944469373550603) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 8412553067204515938358) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 693631315408535564) (lf 14832853205) (lf 14832853205)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 6375858207) (lf 1117015861950873696) (lf 6375858207) (lf 6375858207)) (node (lf 17248542881) (lf 8486484158687564480566) (lf 17248542881) (lf 17248542881)) (node (lf 123710025195679) (lf 6272568606372032331796) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112710479093893) (lf 3440993) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056197) (lf 9150503878454858579992) (lf 12148056197) (lf 12148056197)) (node (lf 1630405) (lf 9150612001129799385178) (lf 1630405) (lf 1630405)) (node (lf 108203214782563847118798918) (lf 8781541974282720559126) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7748434236364146507923) (lf 837753097467133963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062946280693858444) (lf 8412670146501176623132) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 1071978764957499486) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 8781650087062056714310) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929301) (lf 1008905281637974068) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405351) (lf 8264961099116549947444) (lf 3691405351) (lf 3691405351)) (node (lf 118211661586583) (lf 7453367386077380771848) (lf 118211661586583) (lf 118211661586583)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 53328528777233) (lf 8043483061248158040088) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 8265105217603160948794) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 7674755343157132083220) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (node (lf 15503515811) (lf 8412724187497681911832) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 1103478675124649996) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 8191210137324945391642) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 86321931657349) (lf 1116976279532273688) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 9150620974244193681436) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 666607518621007880) (lf 123709085556881) (lf 123709085556881)) (lf 2007253)) (node (node (lf 102815008792731) (lf 963870384875814966) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107989974220161190) (lf 8412634130898297126964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843413) (lf 5682263784414951669772) (lf 1843413) (lf 1843413)) (lf 3326223))) (node (node (node (lf 581639) (lf 3293511) (lf 581639) (lf 581639)) (node (lf 15100813465) (lf 6715425574329711493144) (lf 15100813465) (lf 15100813465)) (node (lf 14295802051) (lf 9150593979034708475980) (lf 14295802051) (lf 14295802051)) (node (lf 6913024067) (lf 720658410730946582) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 10994466657705893576714) (lf 9150359765465805717532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495237412451287052) (lf 936833392740794394) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857051963562) (lf 936836690403262496) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1237015) (lf 1026906486007955484) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 6051225685288554807304) (lf 14698569923) (lf 14698569923)) (lf 16577781975)) (node (node (lf 33537319477275) (lf 1035930175722176523) (lf 33537319477275) (lf 33537319477275)) (node (lf 11584834534455804051482) (lf 8486484157588052852788) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558295504352788506) (lf 6272568601973985820684) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375389))) (node (node (node (lf 221195) (lf 3490133) (lf 221195) (lf 221195)) (node (lf 8338730055520019054755) (lf 8412535036313332006936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 8486529211176512684116) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134604253569890156580) (lf 8781442895090918227990) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 33538393350181) (lf 8264961085922410414108) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 936857581996605510) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 8781650069469870669862) (lf 7449747505) (lf 7449747505))) (node (node (lf 6715326495144419672198) (lf 1035922479140667403) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 8265105209906579554348) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 7674566185375712411656) (lf 47834326425623) (lf 47834326425623)) (lf 7449862207)) (node (node (lf 121506572181645) (lf 1008923973335646294) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 8043699250522946633782) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 7453205258689818394636) (lf 15101305037) (lf 15101305037)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p44008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20481a50a790ae1e8a403c807048d429621a84b6a007400c0614fd586563f52851c103213d428642c886591ca219284fc33701b140161d082ba8f6b016406187b511c61e8c03780071fad216e07f82628f73030c802816680db030c3da87b911c623543d1885b00da0024240509781861ed43dc88e311aa1e8c42d9097090142761da8418a137019419c80d8a11f085c03f908ea13318c42995097801201ba84ac04d0159424e28c862ea1230eac7f4508f821642361d59034a11714f406c508980660242843c0e70a121e5280cc50100b24062842c0590905420e02c800900d91efe3df80c2a10318c4123507f809e029283ec0590322059a3cac0590f291e6e2c0850f0f36121a82fc19120bd41ee3da80c2a0f30164039507781861ed447187a300dd3f5e7eb82b4a0eb06547f448d191d6234438d507180b241c2839c3db081920663d388189fa33f440395071806a01aa837c19101ca0c947f4506d80b201b2807c059006e01b27f4c059201e22643fe82b30026001c7f4500f80b21eac3e5900ea007400c15c4847917e211a835c10b042a02041ed83ab036e418c834d0070fb1419e03182310b2a0602429c8d510a54196137831a90c3212c43047b78f6e030a81cd03904851ec63d387b0a0c7042c0b250618a9618342ed483591d620d282fc05901ca083c1218165100f401c3f647b3900e22643d9502981ea0c54814505d84aa080a82dc237084d416644c8798a0af1dbc46c88eb11d1415624a85a88f431e8443f505391f22236475888c91b7237446d47bd8f7a030a828c405084d413e44488a511fd21e647588788ff323543fc8fd4a09b1d3c3088784a09708ac20c5049821e075a823cffd085541161b4840707bd3ff60798ffc91eb23dc47a8fb0a087146c06c504186960b6281fc5270c551e76078879c9f9f031c7e7480191c6200281ec2690d3a0aea81dc8d50ff140e63f687a791aa1e9a81bc191048540d602d80c3200a05b2419c8f7106540ce06a84188f5f23943d74f3f8e361dbc79f88cea06340b43c2502f8e663ec4816c76f1e7e23d2815cf2f11513f8e38d8fe3115140a602680a4a04f0a34169502591ca200a801d0030ff1406e12c842a9fff017480d47f5809e02a23cec04301491e6e43080c30f3a1efa3c8c7f50ffa1e443cd87a310be3ffa811c7b901851e5606187b50f721e443ca87a310b63ffe7ff806ea043030c24187b9203f235442d501d8ffa226442f501b84d20ad280cc4350905405e21a85810911405602d803301ba404e0ca8ff6a023042c80047c780b6039c0ca80c30f6a1ee43c887950f461f1c807c06b000a0592806c08d06a21ebc4728816a017145406c5009a00a030a800d0010185401e46a87c6a00b1f1c801c8d50f7140063dd8f6102c9206e3cd881a9fff00242414ffd83f23f3a7fdc8290f87238c3e14ff980b600d407281911fef01ac7e8c0c31fa21e8a7fac419044a10aa7f2cfe50fe93fce10a81649fe3238c3fa47d791ca1f5a42bc8e310ad3fbe0758fed8486030c7e887e89fd7106419d842a8f931f2445f87fa9fd305940358fe78f863f9647187a28f8323943e04fe391ee233a7f0c0eb10293f7e7c480d89fbb1e6c3fe4fdb868a0f0a7ecc0ed04853f5e3fe80c30f361ef27eac26905653f4e08a81d6902b0d4406188151fa3238c3da4fcf809602927e6c0c71f97032420c48c791fa1c143cfc79f118d3f263a28fc78f063cc6798876a9f8b0a841c94fc384ee09e43984f898c0e3e227e0c25b1f7f0d7421547a18f4223827dec07b05b13eee11b842a9f7308f431b4fb782ea0f0a7dac09909f93ece0da81ea9f631d143c2481d91d620727d7c1411f5b1d041b583949f57035c316481f8ede18e440f88e89f5309c40174fa78c6e1cdc2a3889f10f615aa7d2c7510f093e8e31a8fa190f2207e475889c84e71dbc139881e9f3f1cfc1b6814907293e762a38f8691a7234c38d4f9b8fc621ee46e887a9117222c47b87de9f33040421547d18f421f427cbc73b0eb21db27cac893114a20ea7c9c8771f2323dc4454f8f911623dc46b4f8d90ee220e47b88829f17237440f4f8984ae02641024f878eae3e160b185849f071c7c7a24f8186820bc27bfc6030dce11d42794f7d8dc63dee2fc84c309e53de63c087031eef23d447b88c09eeb18d47b9c8db11ba227a7b8c5a30b3a047a7b6c7750bfa3db27b7c7750bfe3db613182250849191e21f864687271d041c94f699ed23dae35e86c318c93da663186c118c13d9e06380cb0c55210647188409ecb032c06a82629ec721747b0c8bf0f913d7e1b683929ebb03440174f5b8e6a1a047acc76f115a09ce46e88ec84e309c413987309eaf1d6c3124f558a4e03627a9c5ff09f13d4611386269e9f03e411181a304c53d3608681548ca717fc27e464f867a1be2323c51d09991906329864f0ef918fe323863f0ef918a611382630f1a19043be44e38872138a312c62901aa18927a5c2270c92146431544e389c63d2628a84cc852f0aac14b802e9e8f1c847a2c6070ef93d0e2ec8f418ede222c79fc8f711cd3cf613a82f09e772364455c8eb11553ce61838f378ede203c46488ee9e6b1c843758f338bfe1df22a0c6ad1e5514e629c854101b13cc646b8f2f91ee23d2796c5550aae00ba795c275067e0b1a794c60d0a9617623b5c7330ed5) (q (ReplayFast.packedGroup 6 0xd041f5904aa2e7017442f901f1fba408c00782b4a2e3020c2868862a2df03cc06c4ebf8bf217c2726ce4d042a45ba726ce4d1c8e087475f4e4d8436085c10f8e4ca2df086410b8e88a2db10d48b5c48322d3429c0375167844e04048574f6380b616044758f6302d94596193840ca2c700dc8b0c0e700dd457e33586d6a2bb1ef4424840ca2b718041045159806e120c8abd0a720d9455602180a6a2a718842ac85eaa2a308a408a81cea29f1bac27d514d819619ac872514b874605928a4c11b06da073a8a3c21100d5451610d83ab02c9450e2ac85f50c3617aa8a0c595030d44fe087822103e6073a87ac6e121e944f60e781d3023a17aa865c673219544ee01581110226126c89cc6a30d521cc289bc0ff1ffa07e40258317062a029c88486030e7e447289ac6050ef944ce1d590cca263110c2208730a25f2184240512d9fca0ad2421c3ab10861f24159512b806a01c2894c8bb111e176287fc20d21fd449e2a485d8a24b0dac1c950c9a1920c1a891c52309354486139838ea23f018c11780d88f6341b43d8808ea23b10843be511b8dc61b7288cc6650d053b6e76c86fb1db5445e1d08fd4a16f018c85b511581ba00cc83651138c061df20dbc3db042e06da888c41301b1443e19d823321613d561198f54a21b10743be510b86b202a2884c15502ba04441c951078df219ac36e5105885e1202144c0390511440e3d19078a20304340c3428985f60a2287fc03303ba01aa87ed0e907b943ee00b8482a1f3149c87250f787360ae27aac3491ea943d633286dca1e719ac35b50f1874a3fcc3e482b8a1df146431650cfa19e3f52876c3a51fe500ee17d803aa1d70d8c1ee47979ec21e5a874c833119d439e2c0816ca1cb0d2437c50e38ee610aa870c139051e00ba86fc57b0d1a126a86ec2710559436e34b90031ffd436634b90d7885e120a86ac0d70831434e3728318a1a308bc086817ea19f1fec41783cea18f1b8c3be50bf9eb219fa859c029022e0e5415650a588d61b9c7c18682a11f0e947ea87c91fe542263e18ff2a10f090c3d9c7ed0f4e41e2046c6e5063500ee01d8267011a1ecc16f50858202098a83ecfe720d910f621e843b0e6120168368fe71fe51fce2af85f0883f107c3be428984ce0e2c16f82890fe6201283dc8e920df228c31a503d90e223a280bc1911fe5405617990c6a01b062483c43c583021d8c1df43bd877a1ca41e25003a03a120a039c05900e53fe603e900c9faf01747eb4f6f80ba400a7b6c083210d1e4602f879091ef083c7fc48f380fa4052478c083214923be198908e91db017c81e48eb8a16405a473c6071edd23963028f6c91c7083c85f48dd80ce42ca46ac20f20f9234e107906e9193140c84248bf80fa4222037c05900dd01c602c80708cff1cd433f41b780fe06da159c05d0565024603e809085bf020416f41b980fe06e20ddc07f0375121602f84848907017c241408d80fa0232259c0830965120602f84808913017c244448780be121a15bc05d056d0aee02e82ba856b017415a42b980ba0ae20b6c05b02d9059e02d816682d3016c0b4416b80b605aa0b2c05b02c912c604184b0896b020c25a408f80fa023a45ec52f09b10e3e39c838e8adf1cdc2b7456d8e6e15b22b5c7370ad50b8604082e0896f020c25b45698e6e15a2340c7350d0119ee39a867a8cfb1cd433e48bb91ba234a45cc8dd1171221e46e8886904f237441348ad91ba22b2452c8eb11cd21ae475886a901723ac40547e191d61f82416c8d510591fce46a87f290c7238c83d478f91c61e3a426c8e310c520f6426883c904721344114813909a204a3f3c84d0fcd1f4e42687d2914722944514893914a224a444c8a5111121fe452887e90e3229443847e5914a1f9245ac8c9117521be464886e915f2324457471b91ee1c6a43ac8f71169212e425887490ab212c42a4899913222f2418c8991061100e45f8402912f22fc44b482f917e20ba3f7c8bf0fdd1e4e472879290a3239442847f191ca1fc23b7c8f30edd23a6478876e91cf23a43b748cf91ce1dba41fc8ef0edd1e66476876e8e37233c38d4403907e100a00cc79900311e5e3cb80188f271e4c00c478f8f1e0062035c0e500b201aa866c3db042e0cb42064fd580ba3f527f9c10b00b63fca342c73d0d090e5e3a083968a8301942a042c780ca0b1a0bfc06302fd06160318184830f018c0c3418380c6060a0c0c06303011a0e39e86828d171cf434546878e7a1a1a344c73d0d1115e639f8578872b1d041ca43998e820e623b6c73b0ed93d7e3a08f5e9e57019479550398dce1df2035d03900d5432e338802ea1932084407c8c9101d431e19390c581d60d423fcc3a10ff1200e03f821707b60cc413483ab1005418e37584f29087085c02e83ab20c501ce073807290070b8440188e51085430e113864504c5126e033849aa18318ac31690758ab217c2424c899109141ce07390748ff30cc402e82170ff241ca82cc77508493fa61d28fe896fb18445be48679096219a3eac8e30fa91ff600c90590ff942fe084818b02c942f6015847aa17700a40eb50b989e602a285bc22301b14016016847a8f77017480240c38f76030a421c84320e541ae02e906aa16b088c21350b38206145c06c50b1820642be28c80d8a15b03ec06c48458a4a03623fcc7f9108942ae02c8ff6a153) (ReplayFast.packedGroup 6 0x3dc2a151e5907e471e3cf8708a35303dc05451a18e4a1a128cdc72d0d11465e43f88e8a32747ac41f44db8c1e18da0f4c1e911b2136c51287452331450e3018cb988d215e20f4c88d10d601fc04181e9232e28748c991c683d3223443581e90106450c50e919b13ee46842bc844b117a32e28cdc4db144a1b0c446886b03d21d14399807f010645dc45291810ed628448f589e711c2130c4bf86e3114647842258f7d235214ac4b186350c7a182c0f2919b0bd5478643c88ab0cf61c542b4514389b62894435808300fa450c4f385bf13ee114426f514389b62894361888d115607a403f80830dc6450c4fb91a10af2112c2d5867b140e195c38a91e11422130c36e86d70bd60d0c30e86f8a3c3185c2f05143911a01fc04191771422130c8a1844b19b9450e041888d00fe45dc5089143140e47362a388790ad146462a9857889b71b8426d88d9111a464450e91970e7a45ea8c8c4db11b221ac8c891cd0896020c26d88d9111a01fc0f491e113ee45dc50886e111c2228c2fc91e523d625fc8d4896307fe0fec4d489df054e47b61b68396a353028c8d451eb87fa0fe44d489df23d30db41ca51e589b6236439988a4a39b020c26d88d9111a01fc0f491e113ee45dc50886e111ae3cbc43c85690a8a47944f385f90e8a199426185eb239a1b5a8f3c6ed0f01479626d88d910d6020c03e84dea3c7199414e8684a3c301fc04191a1237a28442fb846f0af1477e3b185a8a3b31d8c1e044dba3be28743a2876b23b224ec2dd85c7140e27dc308854709b646ce370911889b7020c03e844b08d615a44f3887d10ee21bc79791b309b547660f491d8a3bf07a42e6893b23b30f344d491d385420e628e6c6ed2393182c3c04cdd8a763df265cc46913cd273e3b18175078107a64e78a1103d2287409091c9239a33744bf8cb912c60ffc1fd89a913be1d043c6877d0bfe17f48cb89e713ee223c2a4887b0ada114451282a71ebd32e68e489cf142207a450e81210c021e343be873f197147364e78a1102421ccc03f808300fa233c4748f910fca45dc0f791cd13ed337620083fd12c626a44e78a110242053c65cd1c513ed273e8e491d903d228742fa8121139e45ec8ef89df0bea240c03f807d0e8226a41ff83fd12c625fc8e981c719ba17b465c84130822187404b80d8a3bf17d41fb89a923bb1e348edc7410ef940be17483f4939f1ccc47487e50bea1ccc03f807d119e07bc4198963139e277c8e981c7205e182c2f651c982421ccc03f808300fa476c41f88e910de1f940f789630dc61b844f38a2509be11448e489f6a3b7476c438808300fa1b8c37086e513ce28944bf84df08020ff422889631352053c4fb51db8e8a23843709199144947660f48a1d0bea04843a285450e42154c4fb856b10fe23843b5878d0efa1b0c8ebc6e11449475633286d6a3a710142fa81c707e21c8c8bd49cf80fe02041f084050fc31e3412c842683d307a44fb8121139e227443c856b0a8e281c2b7844b10d61f848cd91c514221ccc481808300fa229426e89e70bf2130c7be86e30bd63afc8a984fb01ee08b408781f701b2073c4b18411230d47462fc84c30bd5473e2fd9038939f07a44fb87e10c6a1844503860b0c7a04848cd91c51422273c2dd893a939f240c11e83cb079a258c4e789a90bf61d8c1b5874102960e4c2f58731088e43828ddc4bf0bd5466e8e28a110a8a15642b58a0710f21844453c89d0c6907a63f0812100fe01f40f491c912c608f449d814913520ffc0f787e7114e18d430885b1140d40e60e385ec83d31f84090807f00fa07a43f388a70c791f8681c89f70e8a46ec3b588d911c21f8445191cf233647328e7d03913ee1f84090807f00fa18cc0f4c1e9239b47244b151cb8cd200ba8e4c14f028626a41e6893aa337048403f807d03de3ee41ff919aa37740e44fb85ad140e18442e3893b23760f344d48fb9029e258a8e3ca11237b183c2ee51a180fe020c2a28553234146ee44d8f2f207227dc2d68a070c2246ca81cc52b0242471450890392376227281cc121238a28448de9038a38b01fc0419177238715248e0c88f237f21ec2b551bd8a5604843a291bd0ed646ec46c51bd8c6646f447c91b2a37b14ac8ddc8790ade112c2978f7d13cd46ce3a291a58df61e0281cc12100fe01f404086370c16183c3088a11140e15648d9903911b21f8441a887903de15ac4b187190bf60f8c8d285eca07304843a2873300fe01f43b591b903de258c2fd85ed03ee40e43618a24a07340e429587730a5e279c23584fca3731f9c3b751b3a36646de4b183fb08020ffc4ef897f135246d614c8f5ea367183c5088611140e156430585fb0bda071c4ef83f907ee25fc4d4814112760f2c4e791b18532449281cc52f0d86279c51285f90e7a40e28d7c14d0af146b63348667005d46ae2958634a353082427e82370a5618f28d3c53d09f146960e389dea347154c2f551a18bbe28428cfc54b0bc1467609781eea33724ec0a489a8a3331b0c3b5519780fe020c2fa85fd142245dc4fb519585d21b628c9c5f9232346044f3518f8cca1a128c6c8cf06c620cc1f15057a0ae1daa8c5c2e907dd46264378890a30f10041ff897f13520ba48c2c36d07dd460e1b183e2a303020c03e917ca2ff0d64212517d8a5e13728bdc78d0ef945e61b4840707c945de2a485dea2eb))) (q (ReplayFast.packedGroup 6 0x6547374f1f81a2033c03380650d1a1be477fcf1f1dfa3be43488efe9e3f4bcc78e86931e3d4bce34b869d1e4d24b62e8892ca5e328bc44d52ef80ce01943ac90f2925b0344066893125da245c3c588310e521d6c494862d125a10147d2906fa0de23fa496c931019a031403280631d12101c48e83f1084e06cc11b82630c76071c44e892d111a4182976c75d10614bae00d80250dce1bac15652e98bf6071c10149558c76226644c8f869247255449152e78bf61df27c6c5851f1a15a28cdc6e9054e466c1c952e580ca018c1b583c2a5c7019c03292e18cc61ada44cc88311351fc62a386c51f1a3e1a362c12b13ed0a2e132885910be1fc47ee889905160adc1e486c4a1071ea442e908309014b7e36986d50d61459610891649fd306547f447918f220ad296ec11b0222080a96dc37307e14b662fd8208a5af099496ac33305694b4e37a866b0d6142761a2909ca5a313ac967c43909993fb61088feca59b0ca40709022a597175c0dd52c9842a042c0b652c781e607d40524447888e1cc2962c0c50872014c017419f833e0602961c32b05754b06029857708f54afe08c859f030d4af610d816ca57717e425d9152a0930814824915aa5730b7425786dea56f4adc95c8a4302562c7a95cc127025e2a9a95bca6d15de04a45e54923920a248c097891092ab4adc4a3812b12a94ade094812713254ad6525808b14694ace3a3876aa5631544957c7630e614ab63008654a557089490052a98cfa1c542b552a78e8a1daa952c7150ace19fa94cc40125314a8e3bd92a1840a080c02580a8a53f130c27d529d8cc61a0a94dc87111614a660459297907e21bc27052958eea1dcc25e84f8a5270dc409e8396a523183c2ec528fa07a22f2946c6eb01460c6a945c46108e600ba85ec01d21794a2602780aca50f10941a58704a50b22b446252838eb220c2940c401114944b6896806ea4ff01ec16d527d90ee3a3644185849ce73a341d08e729deb04a44fb4e9183f644726f5c6590e6a3cfa6f2ce911bd613446f24e9189a613547484e899d120e9477a527b8f16109a93cce450336350a93bc1631cba066c6ab52758a5e41ea418c78b0ed900664188018a4e7480c31b5271a32e27da3cbc79711c549be12f842aa4db3cbc3c1526b88a219ea934c60709f1499e1fd81b50ede20f48224821915e2082665c12f199549963b787e703dd498e2a4856aa4c31d5c0b1812924bf16147c6856aa4bb208c440525b8aa617c292cc83f0f3e1c0a92bc83f115e19ea8b6c50922d9495688386daa4a71bb4928d02d0f05493e167842aa49b20c43d5524b8c1e176a924c255084d1e863d0856aa48f0d64215524586961c1a8dfd1bf0f31490e8cb8568a0af1ccc82b52418e1e1c542c1523f84f609f4398523d913a18da91dc62d018e150a91cc509086a1224850d0a1096d48de322862ca46b040c2a152338a1a10d434e8488a463042c3dc522f8bf216d2916c331043e408a915c145073148a607a83110151489e11583eb039d48963a68782a44703fc910c22501b1487e07f921d844e036290dc337061e486613782f0a42f23d446b50398ab240e216acf2b05a9485626984d11b99484e38292118f3e237a8abd1570901483e82985daa41b1b7c37184cc9d3f04040798dd29cdb3a7474f86931cd945a62819169090d482e019920989a6023a903c05102b1481635682c6a407228c4745201868203628ffc6e30db147f6084810b1b7d1ee602d87b8a3f7015401751f98cda1d8439851f786b61bac04d831a85bf0c8c13382f505bd47d62888691090547ce1148115030d4026107900902d547c61f58f80862f0c5c8f7c0f50151475e21381fb0ef946de207837307dd464e30380a30411461e19d8418a0b7149c327505193ee184443b8a2f9e5e1e02512c61112763e9c50ec40520b5284626585f2940f196433e49f78a8e15aa4f3c6a110ea22a249dc5471275277e455867c935318dc4b1c8a311fd24ee826856b120721ec47d45cf82820e522e0c5fd22f516d62ac85ec82bb043c0e7415782ba00740ab41e9920607a42da91b683d31f9403e85b512c601fc0f681ef03d228bc2e089a9143917062da896303d228bc2e085cf13ee04a449d49a9847a279a4bfc46f0d05240e503890311d2281c408890300fa020439a8739144a26a4332868505020a9c185897e920716d44b1890308020ffc1fd897f1352277c8c3836d05d20e541c9841307ea0144149810f005e074433884cb0db9281e2da89630dc2289439a88e90dca10044bf47f38e76464a2dac7f3142207a4517807f01061e2c2da8a1d0c1e46f4449888d11fe227431b823723ae27dc2d78a0720a241328ebc60f010601fc8de888d113a18dc447888703d228bc2a491c523ae16e450351d783d228bc3a785850316279a2dac1e9145e1fcc508878b00fe020c12c85b50b82281c4fb874f0c2e45dc44988ff20a21e124f3c5d112751fce0f48a2f0e7617ec8c991d70dca279c2fd890312fe47bc1fe83f91352277c09c814b038e0db47af83f504de1b343f9802ea3df1cd479b897f0ee6279c03f807d01020c2c184828105060d2c4d48393085610947af836f03f207cc7c08df093cf17ec0f48a2f0e76279c8c9c78b0ef9279e8c991ef143a460437189e6a3df07a42e58a2ea32721bc3708a250dca1cd48c9897ea3d7) (q (ReplayFast.packedGroup 6 0x4f2e3779224a793088406c53c788d61a229e2c3f707fe2c2a9e1c3c91845402602d9008a7831a5c79853bf8d821bbc79853bd8d864eee45288d9254d4ee646c876aa76f08dc21153b586b20c7a9d9c4a10d694ec61108426a75f236c3b553ad877a1d929d5c53d275311b427e53a793f20f244dc53a587ee0ffc584518d87ee46329d1c73707fe04bc93253a18dde4e7e3088f30a73b2ec41fd8aeea0931804824514184624502870c29f21c142ce08690b29ff303847fc51478336451a4f3c6bd13cd420e0749082a59b01f4966522d80ba48b2828c74f20a148ee28c923aa2d303a48b44f63843a3d8a421c331108544ee292913aa0e70c948394fb387f63eca99dc6e526754b2e10c92caa53f17e494f52b18e7e4ac2911c33b244549862a39260a46f089c91b514b8436452a9cdc50911e123b619788ec91d7017c475538d8bf64e329c2c5f727094d262809348a68308b49a05327845a4c9a97fc60725fd067e111819ea13b08bc84e53998d7a281a902c347240940e62fd903891c7016c47149ef87ee27ba8eac6e123a93cf619f8f3ca72f013415653958e721dba9c9c4390af14e4634e8790a71b071c2f7538b838e4e262f6872f07e927be03f80812305279629389738686036249bc52f0c6907b60f689a1126e1b94305877b00fe020c1fb83fd271225cc4f288691e5e3e442ee8979038e27bc4bb85530be21b348db83f312e227ce2028fa493df27cc50c49e594321b944f2808300fa137c9c5845112ed24de4d08739207a26844f286e100fa020c26f918113de4e2c2e689370b9624941e689faa71727948c085bf13dd24de228893683db26844f281ed13de4604434886f1f224e2c9c686e527221dec0e385ed0bde1cbc36683f4a7231ce49c883fd107d4e4603f8083237a25e29c6c6e527194e3e39c83f7107d4e369c683f707fa25ca9c6c739107d4e2e39c883f27130ffc1fe86e5128907b60f689a0a7070ff4141830a83db16fc0f689f30dc224de2e585cd14520f3449b4a198dca1b844be49f393ca1ce4041807d08a2137c436886f115a21ec2b78569254a0e3441f41ed93ca1dec3b9807f010601f404086e50dc225dc4f983fd05060c2c40887e510e213742958655046e09640f6895693df2794041807d01021b94370897b14320ff4141830b102221c426f845113de4e0c2e38a21079a24ca9c3c25925594e160e3934ea707172c50c84510b8a27ba4f2c6e113c9466679b830893cb466437189e4a3334e0c3729198a7071ce403e808105064dfe1fe937b9e6e0c2a8ccc6e312e93e5e1b983be93434dfc9bd808300fa137443788a1233226847cb834b0ee63eec31e5199810601f49bd84dd10da236c37089a50b9616cc4d7899b0e9246629bdc6e1134a020c03e86e3131e14bc4d0938310de4dea9c1c8df1f2e1c042e585b3135e266c9c0c7490ed54dfe371898ea6fb1cd44674f978dc226947cb86bd0d8607a494189ae9f2f1b8c4c786e1134a3e5c228899526fa16fc4d0537d8a5e4604384887111953e5e03e86e3131e1b844d287730106137c43688db115a19ec387865903d23e5c3b589aea6f7137c22885bf132901b603680030022455a9bcc863002212029bbc3bd13a545ae8b582b6a6eb1d841e193738e5a1ada9b8c6650dc21a129b7c2811e71483690686d8a6db0e944e6536b83221ae29b4c0e70f214d9e39783c2a6cb0db41f8536381ee02aa3c8d16b0f214d860ca8070a6bf149c9aec2330c554b0e13492c298971b0c3608c4aa6b70ffc2008b52a6b3198c35853579906114463253558d024d4e9428704a6a3099419882b2a2ab03c48aa534f8aa617b29a6c22d02b94d2e337802e9e631d147988780a69310c426884b0a68f0fd420c5345833603948365343808219e422c53418a3e179c315533f8dc619c426086d6a67b09b4163533b85d20c624f3c659140e1bbc4f35339a0d206ea96ac69d25a94cde3038208a66b180c2bc53338e421c742d4533183ea029a997c5490ad14cb644e863ca657480c31e53298c86175431353278bce0742992c21d264716040b3532184361ae298fc5f909f14c7618980a4a6371a0c3958578a633019c032875f0d6d4c5e1d588d28f63064407287b0917f133c45f531584d23f5a7ffc32b1ffd4c4e011801b0e821cfc0ac53119b5a1354695530f838e4b6a3d8c1dd0f614c363318684a6171d047a2530990ca1fda848c6590cf51ae619890908d6b1ae439286b4a60f00cc7fb47b180661ec2982c7c302c94c0e3a28780a603130c36b52ff8dd6028c27e52fd886a12c2918c21524614bee1418680a2d7005c003916aa5e7048478fc237036124b6496878b0eda1d6497a8f1f0ba224e2977c44b09593e3601b906d08b221443d2495580c60184977492d8f1624b4295806700c24bb42dc85c5095a112c031876d0e861d6497a8da725e625547c68697032a3aaa7c6c9cd13ea28142a381631f19255603180611aae36dc1d289549b4f019c03180611b4e065474d52f9825615ba97bc5470ad145662179158a5eb0344066875b0c594bbe70c92ef032e34be0c98d2ea5df018c70c80611a6335140c78d309c33066c0cc81951c3149de15d87c902d9255634b89cc925b24b406680d10b7218b42e2806300c23c7c97692ef139a286c4fa8a0524ee151c11b8954a5e7019403180611b1e) (ReplayFast.packedGroup 6 0x225e93688c08c33030c44b8618ab5f0ff43cc55ad8e9e152c30b920f0f0956ae04f9336ab5322b49cc55a78e6e40c2ad2c60b2061568e0d98202935326a43c255a18052560aacfcb7d07fa545aacec7110bb5566e297932aab330a041c952f1a5e218da5bec60f16f9565e3078611155922ce1fe828325f60c2c40988b2ab2b12fca83559385fe1c12ac8c48b0891563e00f802902b15326a648584ab1b147c313508b8a6a422aac5c06710895626ab19538a4b718140e3925aa99b152c30694cd20c1561e16784acab0b44c424d541588a24cbca0a8680ab07080c10295818096056293ec54724f955fe065862ca78f1b9c9e3557d8232060aabdc8cb0c69226644c8634aaf303542a15577891e1ac2abad4c91e5155ce2ad848d0891062e0c586368b9f0db42e7557186da3f12ab7c2a10d0d55b62ad8730aad7183c2a4836d2ace223c47d924b1f6206cc2029364aacf21ecab3856a9e833d04a9c55699f22176aab3c121072955967d1932eaac7223c43d932eaac312a416b555f8c224fda465c8a311955576a9b955b809e081a7c3c54b0c1a3e1aaacc60b0b51555e2398686aaab1ca43b6555388d613caaa8c8a511f21e1aaa7d4e924234844a09554d8a56552e3058634aa9304ac931478f8f1e213c22c55478cc61a1aaa2c495289955063b09540aa87182c9815541892a1adaa9fc60f2a7b229c948553b90de21f2a02c657280954e62a485daaa6f080c10380f30151492e2a4924aaa6b0a8c34555338e961d1c60655318ea21e0aa97c5192a5b12ec279552b8a3e18b2a94d50707dd1fc630887f0aa4f04047da552587922712a91c06100ca0b62a90d0610c1a229aa8fc3cb14d154765cf83cb14d5546e31a93df0bb954661b6814f0729545e308860f17a154562028422aa27018403380c501a254462a184acaa1f0894101550da3e606c2a85c0a9041154261f8950786f20dec017550585461a1aa81c3ef0da21cc2a71c3c929c5540639e83790cd21cc2a7fc60d114e3ca2808c05b202153f68378780a9f7103412188410fd153e6308874f29ef40b43c054f58c2241bc98154f38e8a1bbc3608f78a9e31d8416286630d6553be3778f789f2f103c7cb54ed8ee6109aa75c617260553a637786c10e0550463739410a9cf0f3453d54e58dce11d434154e3879a29f2a70c1b30bbd50de2a59436a9bf14bc04584dca9bb1e7425654db85063d6aa6cc6111f71535e9cc88af29ab237ca0954d3881e109aa68c1ab084d533e11e9272a99b223c4438f86945f233c3a686ef0c2228baa65c60f27ed5326443888ea98f0ca440a54c582fe16a2a61c60f2061530611e81ea990b183c64254bf9f1652f638b838ea9770ff456f54b98ec219bc39854b78c2e183c64754b58c06027c23b84fca9670f3453f54b187fe0ff456d54af9e761daaa56c373256152ae30b8c8aa9531cb41f754a7889615e2a52c3c71805528e33482910d0952863af8730a93f0afc337827ea93b17dc2a98055293701442bc53ffa7fe3ec2a4cc41307dd3dd67ba92a69f6b181c7da549787fa23a2a4ac3cb14d9524e32b8682a9231144921548f82420e3aa46c8e91e7e21fc1c2856aa9171524921548988a24782a43c40f28db0b14a3654858f3222b41c292a51e7d520e04581f0a9031c7438f86b0a8ff16046ea545ba8b622c2a3ec6110f01472e345868508f2472aa03c761078517a62f48730a4871cdc921529b8e6e4a6c47453aba80e0e3a94dc87f0d891d763ae876c812b02549d544df89be4a6c33f538b8bf64e2aa3dc445088d51e604584dea8ef1bb435a54758bf6071c3be87210bd951ce29080d8a8e30dcca37c40f07e151b63b08f96a8d71c9c2f6537b81164deaa34c08b11d221c426f5467809a029aa32c821071d517ea2f838ea8c71afc9595461853a0c62a2fc7190ad9517679d92a6a8b721fc2b75459836616d2a2bd28b0d0551562b081cd0bd9514e2028424a8a3465c2b7544f88a24bdaa26c75f0d61512e1f38730a893184493954478e5e0fc2a22c221044a0fcaa21c7450e9a32a2a20c3ef04560742a1fcf590cf950f6050831aa8774ec40e854399e522ae2a1bc6170bb150d63a78617206150ce4b18fb8a72700bc0a99392a86318dc7b9cf730ed532163088c84a85f180c23b91aea85b043c0a9542b8e661cd45f554298c0611a42bc85c702a5509e3c682590a764ab2453c88d114d5096015802102b1508e55e9421878e3082a0fc55b005d50762b7856907164a92a0dc24b01b150660df8204a82f2eb41fd8aeaa82b21fc45854138d824acaa08c46b2539503e2258682a81b1bbc3608fc8a8170f04a04c229022a0742a03c7190ad55016140844b0d113e4e7948f9313ed500e3618704a80303bc1938814a7ff10140d983f0a7fb46e40f853fb8cb21af492b51c3a3864fb2716c23d1c594fe61ac829d063d4fde3a686ef0f014fd616c830f05ad4fce1278426a7e30cc47f44c678c1e184463353ef911a4a429f6c54925213e3e2a492911f1e4a9a9f5c02f06f64fa62ae8730a7cf15248bb8f930ad14f9630b8c8ca7c704341e153e18aba05ec8ef53df9f22226a8c1c3f72305311e9cc8c46a7bb0d6c18f53db90fe238495353d982be161287ec36321f94f5e79793caa7ab015427e53d38a7a04129e8c47905521a229e7c53b0ca94f363998737179d)))) (q (q (ReplayFast.packedGroup 6 0x16ec4984f59a73210047ac53198ec64b92736ca1713fe19ac98c4a179cda267c032806105ae0a8450b82d9069651ac50d80670d6a1bb40fd8a1f0e921b0ca0193afa75e2312736d46b1436019c03296af1cda2712a35d6b12d4e2714032806128d60b5ab58c1fb143e019403086bf142e5ac44cf96b385420b5ab58d6a7138a5abe0fd83c9143d5ab603280632d571cb439283c2ad4f019403183bd080a07eca068a1eab870d8c38d546b850207ec50f83c9133e0a8450b93758cb2570a7f1c06700ca39b60319374941b106c16c41fb9fc601940318e6d125a182c2dc89ff0ba224c42e280611a92008c00d819903363874728861702aa07ec4188a0d03e651aa7f1d2ed138a16e44ff81632d4d39b6b5583a52d4e24b406880cf00ce0194031806125da2714b56899f05ae0a041508a170ea21cd41cf883125061d6c50d86f913fe19649cc8e6d0afa3f8ab56c3c72d574bb44e247a18f421daab54c76125c95a9e2e88930ad4b0d2c21256a3a32a0ba4a5451958dca46527c6c42f1f195a86225852b09594d46237929c8ffb09943fe9350a7e71e2c9f949e78e9a279a839c3a520e5453e051914eabdb17ecaf653878f1a4e1a9e8c6eb27a14a7e371929eabeb17ecafa566d8dd259b2a15c7392855067e086819ea0031cd493944f780b6400227ac4f70ef613d28abc3a126a1400e34e900325a9420e0c890831ec2235400a800522ad48c603f9230ad3f18d44b18784ad3b1cd4452569b86b60d5406c5699825246fab4bc10308555a5634194a325155a4e1b88394ad230404821568f87f622927cdc549025215ac7cd8fb2aa0b0cf490f549384c210a21c2c79910f615ac92183850896524c79f52e386ee0dd43b092e30cc656f494595050b35485e90b92a6ad1b183c7d2568b812e4f72b44c59b2c3d5a1e0b783c2ad0b1c9c394811e82e3541c0178133038615740b8568381e202a2b3ac5fb2ce95436a868200ad030ef416486852cff1cb439283c0acfb0af413f55eb8e8a57aab3dc6ab0e6159e612c915aacef15242b65675ac0217c48a9822d01b159ce3b086b6ace3095c215566f8aa6155c0eb566d8cd20a54342566b841208140879206acd3014c0ac566786ee075a634d4b718d2326ab32c02f03865422b31c55b089105c60b8811eacc3075c066802eaadb1d8cab6565f97924cbc5ed42ab8c2241ea14bc2ab052d558eab193ecacbb0b740d983e0a7d31d7c9f450bba1760bc2b2dc23307e1596630585b4abeb0714afa52af8ab24abab2bc337067a1b62b2ac33705e1594e3769651880a3f22b27c2290301593602a8682ac9708a408a817eac9308ac0eb564783ae08ac2135645887200ba5b3c3fd07ee2d9a875c3f721d5590e22284ccac83018c1178119283e061ab1fc72f072958f61e183bf045e0602638c7851f4a31c2aeec0c72bb94f3639c93ccabd71d3caf5563baa5617c2b1cc1bd0406088c08f56378b0248c2b1ac36b255d58ce1fc9044ac63132c8ea43c5878a0ef2b17c55d023d588e0e085ec852f0a5cb0b9622ac5b1d842cd8730ac57240c2b756299892184462056278786589608c8730ac4704e41ca56218b16164c138561f8ec64fa2b0ec139005d585e1b78371005d166e1ba96168b1f166c2c78730ac3705c40d856198ab25802b0bc377005d36a66ac85811b5131a63088c8898cf319c634424b8c4a18b40e0824b040558563b1855d06ee1cc2b09c787244a32843078ca6ac23028c934560f82820e62b06c72f077d582e39c918c98e31d346164c6998d2185c6385597ab2e2adc30b8aae80db017c03656098eca1cc2b03c5fb2c0b07042f841118222044c39855df8e8a577ab01c377077d506e113862c84a7094ca0d514f8c0e453ab00c5fb0bd527764ee861113b557fe04b8204abeb15842f653898cca1b9417486d90dba1484af995f50e5257fc0e385fb27120fcc7aa92e321f157feaff82e90cca1b9436e86d90a4257ccafa872927a24a34260950725c6193aaffc2e90cca1b9436e86d90a4257cc266802722220fcc0df80d906aa0c6c0fa8422a223104488855fd837e0fcaafdc64f21ca108aafcc6e52bef18048bd55f587ea0fbc0df81c70822036401384cd214a107494655f3812e0d6c18d55f1809a02a2a6dc3fd29b55656397942f038e5652af7d1f3040557b60e385f0abd71d3464a55e997260a0c5f655958e5e56542f855e785062f0a7c2c6171f0957963b086b2abc756fc1c94f858a963e12a11d42317c155a6ab488ceabc31d3c8278780abbf1d3c3a88c18a4db152c936520f8e9e185c2a5920f0f015776065862eabb740b49e555d99fc64e62aebc5490a9631ba29fc53f0a6e03629e1d3c317c552ce0e39470a92b5254a598ba0a92b0f24a4a55d5983a0f245ee55b5ab6a4a9aae9c75f0e624d2e336934aaba319bc15f86b6ab9f071c1f855cd8c2e4ffaae5c4630af1413e8278584ab931c642ed53bd8e6a0ff49de55c78a924ffe46c88d7111a3cbc9ff85daab8b568c83055c3a8c63cec33e55c189e21df2772c34b05a53a3674688d69ccf3b941d28e66ab7f0a3c14f802eab7b1d84162866d091e1adaaddc3610ea222ea24cc4990d753ede3b18fb6a0a7183c92590531f4956e63078abcab6f3e44a9c55b5a9122362ad9c283170956c64438584a4db1d5c0b1926ca993152c936d4c90bb5) (q (ReplayFast.packedGroup 6 0x2cdc32c874d0d7a1bbca29834b06b21c1456c88c3118a230445588b91e5e4e6435093cb05060e84576912515fd514e9418b370f1651dc47e9453279551de37786bd0cb21d3445a86a1055e0b4aa35c3592675511e1509124a75b07ec8f48f5f26ca0144147810f044200bc0e8855f274f132c2f54409843e10248f15377868210629b4d2830f162cdc212934f880a4c669e5902b27314bd694192ed24e33cac16951eb84aa108a8f1c0ef0a0a20528d2c0552c89092e3ba81430b62092a873c4e723d542be44e88f9234a18d27cacf950bb541de45e953b25ed400e0319509022a00ba7f1c32526d13e5e4558879114a1a041c6856c9e8b3e842b44ef98dc63d12736c2210202402a6d3c221039d283602c907693ff13449a149ed874a3f524f0c0fd00c208cc85749dd8a1210d4240427d85e209f436b49db822a4c9a4d3c21d21cd267e37291e29327199436c481f8a5e207a4bfc6e10cca25fa4acc41b036124c62fb934e925b4294a89492981ba45b241bc7a920d913a6494883701a2033431684e903f624b449883cd0e9207ec032806312b20ef4b56840500ce019435b89931333503449c499380ca018c030899292b30f24033806500c6018498c90cf036208dc31b889f1136236c797899f28ee1e02498c06500c60184308895912625ab44c283cb1d1224444c9ca0d036124b6494883701a2033431684e903f624b43088959024224ec4c989312d5a27fc4c2495980ca018cb5c493180ce019435b940d134d24b60fd83cd07920484399892d219e06ac498840508460d644b783fd0b8e49c44dc49319276171c4dc492d8242019c0328063077a5ab4202893b0d6e503449c85c713e924a641b8999079226fcb5b8405281a3f8c50248f58cd6465241bc9db141220dc011801b0b8a17440ac483793b6282441b85d1125120de4ed8a09133220dc09585c513d920de4ed8a09125a5ac44cc80d1019a18b42748837078e26fa41bc92d03120334062806500c601844aa83bd0786098c4ac8f97080a106c39785fb13ba23d42f681b307be20dc7c58931071d276e4ed80d1019a18b427481fb00c601846d3946b13c2063c0cc8d569b4f54940fd49e1935a27846c7c3c713a527864d6806500c601841de83c3080a0d7c1b9904d13c223e41fb881d071e27f614082d693b70344066862d03f6019403189db13fa04846c7892d1b4e274c1de8405127639b26d3c1211b4e39b62e389f89b4f39b449d4d8f93b607ec2e8946a93fb276c06880cd0c5a07ec032806300c206c411b85d128d618dc44d8f2f209a1014736937693b707ec49f96af125927660e3944691eb0fdc1ff88f492b307ec308806506c20d8c4df8f9713b924c614082d091eb25648e789da8a9f04242a7858484cb1444132900289d323d46c784e9079a019403190cf0ec224e41de84052819247625786d691eb23d44988ef91b1e13a42e38da70ece171c0fd87612d6e101448e93ad2d4215244fe491da81a27d247ac9d90b8e13a447a90cf1b1d23d64ec88f503663be46c784e90e86019403185c7077a10142078785079a23e448e88351e0d276647a81b31262033477c8d8f03f613a43a1806300c2008c6d38e9b2d6e10142078785039e23e412a883503623c1c09089db1276276274dc7670ba5369e3b393a71d361d9c1e483cd122e369c48192f491eb24c427487671df20344066862d0e4e17b42fb85fb0ba6008c00d815b0bf2363c0fd806300c25aec20281b1046e18dc47a889aad7707ec3b396b70eca5aec37683c9137e39bca7a56bb80ce019435a56b780ca018c1de56b585064e629fac1b520c1433e1e483cd122d3c1e1b183f707bd267ea09899e9df324c477c861103f53be66c784e9079226fc0328063077a10144988761140a50342744e9b879226fa737c52f1365369e031806113ee048409781b104aa252a6c7c1fb1262266406880cd0c5a18446c78e6f1b4e2442737c18900ca019c77c806100c63a6c01283a5130a433c1de8f07081e4fd47c04d8f83f624c44cc861101a2033431684e900ca018c03096b51b1e5adc73756b9880a39b41de8984ad6f26642bf87672d6e065448856b7933218442e393ad13255ad63a193c1134e1d844c296b50a8e264c4ffc5c713fd4f0634e93c0ad6b39b47d883a5209d13a649881fb09d226b44cc95258c2224b2779c3a31de513a60fd952509d224c4a358a0913f25a862a393ad80ce018497a88f911fe21e445185692d4218d297ac74300ce019403187850f02101437686b5275913a6498872703f6033406280270046006c49692f52d6217440ac96af12aa098c2fd96010fe65ad427486e108f55ad60338061095a1394a8956b183f6184430789fcad5f184449456a78a5e27a2a92c9310e7207ec03280632a4a24b4b5389d3077a101420789e107ee1d0c81856a7878e171c49f55258b8a51ae3088a08a63318444df4e6d80ca018c50fc3a3074239ba50dc3a3142f0e8473849ff879624424cfc3c9139924c63b1875b126226b44e983c70b7624fa498c7631262267c4c249c58c1e571a4cfc3cb0b762442498c76307920f342dd891683f707ec50f8a1713fe24c44cf89c50ec654924e2c1fb143e2714498899f0e5e019403183c32a4927160fd8a1f1cda286c50b89ff00ce018c2d4860b277d24c60fd8a1f142e27fc98c89c50796) (ReplayFast.packedGroup 6 0x13cae080a89f8f29ac3088a669f7b0454b274f9f808a0562790c51d087e126a789c36b00a20e52145c6970516120a786d1730906311600880171fad2cde28985070c69264e3708992965b130c75f4b258de2184c3c04b1d821a060a589c22f03092bfe306863694830154156476d85420e4c394872d0eda1dcc342495dac2e00bc09a8394919b19b424b86b68ae7151c9ed856a869f1b0c12dc73520ae1c3ca1f41a98dc61fca0a4c6ef140e4c64455840511864a1a0a2cc45080e308a03ac0750ae605140a48b3903521b8c58941a98ee62cdc0d4834b0dde1b8459a86590d7a1c1446188ab0cf611442e28b1c8353109420293cb11fa51dc59a883105b61c942548686829301d43708145166e01d42b98b350cb21b043778773069e096c37286e311562b64589867b050611445768b1d073244940a4414580ea1b8403a857325062ce40fd866b03521bb44ae8aff07960f245208aed07260e641b78b250e520514abb802e83534a0c59c8b350d861d149d780750ae64a0c59c8b3528060d2c16982c30351096e3a288c311f2500c12d87828ae723342b98b2c9617105421245738ae62bb49418b3907922bfc16282811e1a0d2c4ae8b0b28013c369418b390ee6109420286c30e8a25747e348cd966e0a044668b39069e2cb63708b34919b15cc4668aec8ae70a041508b3526a60a041508b35069e2cdc36182a1166a0a3c14f82810ef607ec95388d9115619ac3718681164a2c4c22595bf08a22c74ade8f2d0af2052657f8149079629021a7c77326324eb412dc4052d4901d603a857315da0a041508b3524224da459c825b29ae2cda12dc2a1166a0a04908936916721b0c12d829915b23c341a78b2d0cd61a340fd8b252b7e10b4ade8aff07962904247807b1e4236ec83c87a310ae120c2878f30964b1d041b88395026a0444520876116492cb61508b350d860a6414081fb12ba2bfc335915f0db20f2c5208fbd1e7a3e7c8f48b1d026a56fc99f84cb162650545964f0d85422cd4140921126d22ce4361825b1e260a041508b3524224da459c825b0cd6457c36c82a1166a1b0c147829f053207ec4ae8aff079629047de8f3d1f3e47a458e81352b7e591499f8f0d08a22c4a908c25b05422cd414081fb06960b249088b39275a2cdc35a940112ba2bfc335915f0db20f2c21f921b148256fc09a91e8a8034eb459b86c30e8a3c04a0188c3118222ac797867d0f06195c1d086b30ec22bfa9d6c6ef27324a14a01425b85422cd414c828104b60d2c58593539672484694192ed166e2bfc8c7c9e707424c62585c6ed28061b0c46288db254d096e9b48b390dda2b643618b0b231e032403c86f905b20b1457f83cb1482096cb288422a31f463c56c4b0b8e6a149c9a9840520b2108c90888af275a2c2c1fc883ea4234e649085353a632484637a8b36a31f1d1437681fb231e10148888783161623e48d0c3f92d39463e0fd8423231e036413183471f79463e069824f04461be452083cb15fe410616283bc964b0f2c57f457380ea15cc9e281fb119a2ce41e483cd15fe29044ae9041166a0a7414882a3231e10148d082af05820b241628f3d2a76108c59b825b01b2484459289cf0e5a0ddcb4a52118d821d14a098f3111be185c45a8b2d0d42195c26486dca3432ce41e68a4107922bfc0fd83bd02de00bc3339694a31f1d1439c9250a08325743a28281231e4684202878311fa1e7ca01807b20814686140918f29ae2cdc3b086c30e7207ecb0183bf0e5a0dd4ade807b005e0b6414d834b2d41463e15782c513ce2cda4aec6ed0dde2cdc4adc2c50ec219ac35948cda5da2bfc1e385d1148115ce4668b390fe615cc2dc8b248ae74a0c59b82810dde15cc59a936927321af41a593528ae71ce414e883115b21c941fe86830f32112c2b9887b25ee2c72466c3d505020f2457f840f236e0b74a368b370dde1b04a6b8b35119a1b04377895d12b60a7456c834d069e4844a74940d1e62087c282915c919b0a0438288c31156202c9cc8b35053a2b641fe830680eb468459c8733231e2cd403a86c328020d2c1ac835715b2535457f912515da0a0cb5083fd236e0b74183880d102622b446693990e0a2cdc37696aead432b6458596a111861c1437686ef166e5abe16295e4ad430fe445254d595b2468459c873307922bb41c98f5f06de2c2c17883f9114a230c38286ed0db150068c78b3523422ce4a0081a905a25354b578afea9ab0b448d094d516720f34b5041a996721b0c3a2895d12b60abc0d482c5166e196437789e70d4222d445c88fd118a4fdc9e594e90e0a087c19391e3050653568928aec83532ce43a28aff07960f245208aed07260e647af872f0242052458e81a90832093c119822b08561dd42f68b2d0a921e820d4c42303520b6aa00d1a116721b0c3a29401055e0b0c59b86590dde1a8445a94d4a8030b44b5b8aff082a5002b5bd1a116725abe1e596a180f62902a00c3bd1e9e108a8fcc6ed1f9101d68d08b390e5a0e4c57683c9079a2bfc52094010e5a1c941df8405078605bc38f872b03f6503459b94b923f200bc03a82d6a80346848c78b390e5a0e4c57683c915fe195c59a874512ba256c15782c5166e1afc4f386ef05061a8445a88b911fa23149fb93cb29d21c14282821f280154ee1279453882e108a8d0d453166a46844185453a506))) (q (q (ReplayFast.packedGroup 6 0xe6c0c4805901b602e46e583b51b8a41e43d487ef0f66218c00782b28f67084c06d80cb018e031485197a71ba502e61098841034e05bc1cd818900b2036c063806b2f4a37240818dd30c661ecc123406b80fe02e40018dbf081a01ac1ea81d9039d5e9e3198246a693040c6e980ff1b82036c06580c71b9a485480787a30f5a213442593490a66175431886330c4e3752bd2c211064e218a853c483214e41e2423c3b51b960d1c0d3816f02e6018c0c4839b0a42036406d81a51b82211c3698dc6908f0844040832d01863fb442381d9219a10346df83d5039d5e8e040832d20455e7e7ea8dc68c93140c28085050a0e373c6e88dd51bb23c84a8286491b91069e0d38d23016a03040ba818907365e7c6e985030a02141c6e78dd11bb2127c7908dcd0d1a1ab480797a31b895e7e27f817502e612846e7850f2f3e3752bd1cfe50571428e192832b1b92428c6e357a18a365e7e321862ca3f710f48fd579d80ca32dc838906d1b8600c41368037005e10f46e6579b8312419abc4c4830d2e5e2286dc06101f212a41138dcd094a12ac6e78dd3085e140c6eb97870a4e03641908343068e371c86d8dc4af3308c40c0579789065e5634b8dd6af2700d48b657918a0e3762a3fcf5528fd278628789e11ba95e3e3698dd0af1b375cbc38dd285170a2cbc2578b81d201ba145c4a91b9a10bc28182cf1b865d04020828b2f130b346e257878df63762bc2c7011b915e0e20d8dcaaf0301743df8fd710ce005c25b531581024c52bbfc6fd1bad5d8634e8511203e40ec24192d5802e4b524f0c50313c2374a95fc693225a5d82351cdd30d1a0c948968069069632dc3da85030a0e14146e78dd91baa019c3248dc1020a3d546e593171b7a08c4351512d8006003c89646a3891e1254351868d00ce4afc1cd96c11fe21e8c83c806f031200c40c081192c595df68398dbc8c93375c1138523092a18b43249778834702c410d8dbd0b463ef40c481a32ef741e469157798e02374a95fc187257e045c89c57778dfe3722bbac5111bb245347aa57738df61bf46e98dc906762372b09c69d085e14442445037812e0822732c3931f5a01440aa45a18f061d14b09458d8b2e1634398459d8b3a16847e14de181ca40da6eecddd05f60bd46f04ddd9bba0be47325771a67a0b6abb7c4fd00ae181c0ab576d8b364762144c32d0511588e2fd9622aed7181c2794e558592108a71fc19b032a395226ad76b1c7e13546e9576b89ae13446e85769832205aabb3c2230301042608484f6aecb015423d415b8096056ab83c04f0e7a1cfcb83576380a6056ab83c4392e0d401639e873f003e4012bb0c3330f695d7e7b08e898f5201c250fca1f1d115d765228b2102562bc2badc5691e5e1c443c05759973e2d741418c22a38315248e085d8aeaf130c36d4e198236073a698ce191a5e34c2baacd971e563642ba9c55129415d4603d974aae9f11acb9a56cb88d65b2a8dcc52f0c790e162a383849f6746e47d9574d8e521cb4358574b858a0b62ba4d28111f15d1e2a585daae8b1a5c6d553f98dd24fe2ba1c72d0d0d4dce3949372ae83370c33c8dccae7f18b42fa85f0ae771d84b9d573da2fe1dcc18d573b858a1adc39683beae7315642f951cb8dce472ab9bc02d00560df2b9ac6e70d05583e14c960ea7b700ac2af8ebf27b617aa188c31106760fd411580d8ae6700bc0e69508ae6312ec30e85eaae5f199401582e906f6465487a83f50a420734266572d85d24cec18e80f5014d5cae3769402ae5318cc1098246ae4f12f427957258ee210aab91c3490db15c86561852f153d5c56b8a8bceae3f0a0416d571d8c164742b8dca5f14ee04bc51a4f3b9e764e62b8cc73d0e825c5e36186c117d15c562288bc2ae27179c7a8571181d2039c67a570f85d246dab86c38b27315c2e8538070ae13215c427570789d611eab82c12f1785495e32c9256ae072ce40978c7cae0329c41418ac6adff2c8c0958af2adfb1af464156fb82fe00a416356f98d7a2cfab7bcac902562fb2b7ac751080e0fec92856f38dca5bc633586d8addf088442d51358e7e44d2b76c111005d5bae39f83bf078608bcb1392b103014d3675f934d0bd55ba61a59402a77347849dc56e78dda1c0ab72c29d2dc71ba434256e181f2098ab44d689005d54162939504adbf130c9c656dd8a4e147c8af565b845a596ab6dc5bf08f55b6610a820d04323972b6bc05900b6017c6a856d58ef6081240cc81920e15b4e3618b3aada31cfc2fb877cad9f183c981504f8e9e413c3c256838a8e1d3c8268611209d010e0219682a35301348d443dd880e0da41ee45e98bd20fd2b66c7370e722992b65c6e70d155b2608781130bd95b1e30285789ef31af4377874d1ef15b161d096c0ad870d0cb4856c186620ae2b5fc4bf08915836393960cad7b1d7cae888cd005d5aee2889390ad73037403756b7858a0b4aacec60f1e5e3e44ace8780ad5f1cdc45250f3a1e61be2b52c2cd26d15a860148f80aca3042c0b3564fa47e0bc2ae0c22b07d644f2abbc5d503a1535691f8f80903320641a84e478422391aa3bc0cd045a5422a36c4350a12120a9dbc405276d50560458a5ca8030da41ef53db845a073a697c197046e386469753ad92aa24129b4c3b508454d4e040807f1be14a1e1e48a32900f083c0c9880702c93bce1d28ef2a423) (ReplayFast.packedGroup 6 0x1f0cbea945293ff0a2c691839b1b8600d403887a30f865f1c1458dc31bae5f246ea8d23006a0b141cd80d5196e1f0cbea8dc113fe4d146de87a907660eec0be882f2b0a0f446e786c12f955f5611182211b7a3fcc6df57c7844a08bc1158dc12f8e36f240cc0e7064e206420682f305ea371c1ea8f3caef312acbbc57d39ec21ea483c57d1832a348abe7c1931b815f3601a8dc2af97143c1118dc101ca456483c8dcd0f52129c3f797291ba55f261188233044e36f44ff8dc0af83066c6e082232f7b06546de57b78a22141cbd48dceaebf16042435637aebe08946e0963703225edc691575faf6e5d7abddc7a30f86452abafcd23032a348c6e583352f76370411082271b7e3754289975f006a370c16497bd01ce3722bafc22123fa5d7c8a557bb93fe375ab1bd6372f6f0b34b85d70b1bad58de1198dd50a2608ac6df807f0416348c07297bb2c6e5edc6e757bbaf76375abdfc3a31b9527fe6e583a32f82376469180e504165efc6e18035100a41b46df87a30f4a08b43e188511baa5da40b2857b0b0200546e786ad093e3c842508dcd1ba227fc6e957c7a02e36fabe2cd231b960c9c07297bf1b8600d440c82f51b8e15047958dcf0d1a1b4c8b68dd0af83348c07297c11b7e08b46e597c38efe3752be0cdcb1a465efc6e180350746201224ec49d1b995efe11b8e54af7b042c03f820b074613dabddc0d5018e033469180b3065e0cd41948dc71b963724955822f045608cc6e08dbd23fa37540c882c91b8600d483687a30f864c946e784a12f731bec6e957b780fe42acbdac0372f67127c6e657a180ce036419d970b8dfa3722a3fc6912e16121a133c5e5241903ee13a8dc704da370c01280fb0d5a099ca3f8dce81f709d46e3826d1b8615ec01680252f0e373c2c08dd50a4e3d5411980fb246e5e8408257878a4a126ab20c3231b92099c07d457d818202cc1908065086a15f43468f2b058e4cf46e380291b860c8c01a8dc900de1e8c42b84810af6512c6de858101f63d546ea544b845e061a2bec0b3289615f46e4544b886a030424188610f5a02cc65b832322da41e46e3803104ea3cac35586a5032a36f484e964128951a5605983210206426c46e851b0a2a373c6ec8dd10d220b34691857d85925e4c6e143d98d2e45aa1ebd787006a5e2c3d188570a42149c6e88dd5203227742c0857d0d2a1a3c2bd8dbd0d1a035401a978b0f521fbc3d187d506720f5c0d297291b810f5e65a81812df63ef408383b51b7e4b2c6e583d707b23cfab94c0e903365ca2bd8c2cd2eed5ebe3488dd6af131c046eb5183886a120a3efc1ef0fbe3cbc4199183081a0cd49815625859a108a145cdd7094a373c14584ab1ba54b5e1d18dbca1b71dfc6ec401380260ade2528dce8027436c6ea84a91b9a4b5c6e28dd700c21a5c217850f0906217c7ee8fff1b8e0d0c0098dbd04465a44b1240139b8a375c34b84a91b9a10bc86d8dd50a1e120c42f8fdd10ba3d841d282b70026269a96bc4a91bb237346eb8dc50d261bec37e8dd31b920b3c6e192d70ffe218486d8dd50946144c6e7842f2f1158961458dd2a0e71bf46ec416b8b3236f4bd78dd5043a019c0ca816b1b8a41cc6e492231b961ae407497a882d716646de97af1baa08742bd819502d63d843d497b11bb258940398dc8af6308740ca816b1ec21ea428997b126c23722bd8c19501ce0ca43e3800320d94d861648dc3006a4d82bd7c591246d5896356864ea5931ab437c52778d1a1be2840c21b00b60eac0079023206a40ec00982ba801f00340079276a0e30c8419c833b1b8a372c13483ab10030aec3e492c88b3b083c10882df9b7a0ed46e542679bae032c06380c904ce348c07e89db2f0a374a133c0db006a01bc3d1880104ce0b7c6e442678206374c13385030a0e373c3568dd884cf03fc6e081031ba6036c06580c7006a1a340408cb704ce373c8b4978b0af61ea43f7859d017a0cb41978dcb1bb21a9435590711b7a06442c08dd5210218b2838c3b5030e3f9e08b96248b3b016447b88631b7a08341088dbf1b960ed48f942678206374c01a978b0d1a1e8c7f882671b8a1ab413bcdd90df6375a133c26706560ad207dc0fb1a4600d407f8dc10206374c06d80c9041e0644bd78dc504ee1404281859d1ba2373c1638f21073615ec8368fe72ed109de06d80fb1a4603fc6e097af1b8a064410780350102032c0648cb720e2373c13b82c7073641b447b87a3065a1f0c6e5816b075e0edc2bd9584a0e303fc6e080fb1a460644107808100b2040c6e980db210616048388dd50f461e9c43197a3065e372c87c8dd884ef036c07d8d2301fe3704bd78dc504ee09e401680cb196e163424d459d996e140428185051ba2373c6ea859d1e415ebe107832b1fd121160c4819102fe36f20b4c345196e00a408d81690e62587c3af82c682d3041c014815f045615ec1a280650e4a1a94163839b108a05a43e68f6110c21ea4bd78dcf0d9e27746e857af8456149406c977b80f2036cbbd48459b7a064c0ca8dc11a46436c07c88450b515eb642b87c32f5a0e6c1da8dbd032a05aabd6c5411e56373c3468486af5701e408257a98942374abd3c2330da65cfc31757a59fd237128adc015002e059c3e482b4a15b217442f8f611fba059c00982b493b7018485647b3a2b6276a05ccdd5034a37041098ff1034e)) (q (ReplayFast.packedGroup 6 0x3d8443087a909065d7c2438009086a10bc6ea857b00de37446e6862f0c5a348c36385e50bce2cb4b6d82cb261948566e98e9f01fa3704691819120f1201e1cd86a51bb212d405e80b3020e201c6e483271b960ed46de92151a465de46eb5215832a4fc2403c01305920b346e18d231bae451c34a8dd28d4b05ac6e784b5018202cc19080290dda0cd41948dcb1b921a946e884350fba0ed46de82cd1a46375c0ca8691214d1f766e782c705921a3426a8dc32f26348a352c3291b920cbc6e383351b961bb40b58dcf096a0c8401480130d4a0b1c16484d51b86348c6eb92df0d2a45d4b428dd306ba0f5c88f46a5865e371c36a83291b920cd46e584b5016632dc1cd8377076a0edc3988dbd023a36fc16482cd1b86348c01a8195100905ae25a8cb702d637443ec86a51bb11f660158029240a1ab436783770fb11a961908023002605ac6e8851d01b20ca41ae8dc882d712d405e80b3020e1a941cd83770fba372c1da816b1b7a201c6ec832f0652371c6e4921b1b860b346918195214700d483ed07d02c9201e6de802b0d5a5e1c2ae8169023d1f761bb84b5005632dc19a832d1bb2371c35686d10fb3587cbc3416bafba5ea405e86a5096a0ed46de839b020e06540b28f610f5201a48f484af064200ac01180130a561f646ec85250d5a0364bc3936102d604123ecc01d00521bb419791d51b8e0ba49b582ad2f991a9625a8029002648146ec8dd7066a5dcc6e546338d4a59ea25acdc50656371c1988dcb0fb20fac0158023003a541c31983331bb200a40098cb70da212d46ea87dd0aba4fac2d2811e8fbb5e9c2b0862e896b37141958dc7066637643698dd10662372c3ec83eb1b7e0f5401190a31ba6030408385d725961f7443384b7096a10d490a849f1b9d1f666e283251b92004c19086330662372c01180d90656371c014835b1f0118ce0118dc52146374c1958dc7064a37241988dcb066637640598321020e004c65b85271baa1f6420c841b07360ddc6e086d10c66589c1dc88071b791f661998dd90a4237442928dcf086a149c6ea832b1b8e0cc46e580c1020e0f541f58dbf25961f6480f9796a1470ccc6ec80130a36428a400c3330b021a7440056378a0e14446e988dd1b9d4fc6be98164a28f004c6eb914706ba426a3efc21b0f4e016c86c97a31b8e1e8c42b8013001a0054002810b10c60cc41938dc51b920b3469193f105923cac6e18dd7228e0e6c84d87df01fe37028a3c52507ae373a3efc7a9105e1fbc3d18841043606448a3972907a20f3c1c387dea7e31a3435688c91b9d4dae86c906ca64700d48a2c2c91b85410e283833520453e362928013067a276a421c33d20851ed63ff8ff110c21e8c241800900e1135616686b4856f375c1eb8dc28563086c7f440fb9fba4b0a009c8431ba6436400985051baa03ec7c68d228027004c69180fb89aa0ada009c0131b82210c6e990d901f63714158807f000600346df8229045636f46e5819120fa4512158c8431ba6436415880fb1b8a082c3da83311b9608bc11596371b7a36fc918d0790f461f0c87640139086374c86c80fb1b8a082c0098223044a348c6de93f11b95436607497dc856313546e782b11e1b12946914a0d90ca12ca158ca0d01f6371419882b11b9658dcbe997c6941b13546e780fb1b8a082c24f8dd71b9a4afc01b8dd9141a21ce04080832f1e371a26ac8431ba603ec6e2850309aa36f411782231b96370419880ed10e6348c744d7950f2121ce4218dd30a0613546de82291b7e01fc10580fb1b8a01741118dc101da08bc6e583312046407c43944d59086374c28180fb1b8a01741058e891b8203b426a85811baa08cc1168dcb1b7e47f419883ab00fe408c27b901f0322348c439c4a91bae43646e644d59086374c7448dc101da140c7868dcb045636fc26a81932461135699188431ba63a246e08f0d1b9608cc6ea86330a0603b48418d2301f63714199832b1bb2371c25484871b9a407c43985330da61352991c0fb2f2a3712786c8431ba63a246e0850301da03ec6e283312f2a4202744c8431ba6140c07d8dc50026088411382251a4636fc6ea8dcb01d216044774843908612ac69148439bae03ec6e28f0d01ca37041118221044a36f46df8dcb07565f04bea88431ec2001c7444f0da6d603ec6e2820b0942373c34b8f0d0662372cb1b97d3264558de112822f1b8206446de52bf86664afa9b5c0b51f1a375428793458942373a7c6c0fb1b8a082c1188233044e36f46e5936b1b8103ee07d8f8d1b820a2c11197bd1a453e3607d82371f1a348c16681931b7a44ae11784229f1b066c07dc20b268a1f0cb1b8dc9059a0b246eb8d2301f65f248958dcb1baa1ea43f797d71b82039412397290c62374c06a80c70a86128425384cf1b9e3734ba08f8cafaf088c96b97d4ac6f5f5c4ffc0e72fb903ee9a287c313fe082c117822b264636f48fe8dcf2c6e059c6ec80fb24095f761458d22afaf0d2c4ff828b2fae373c16d826d2fb74814becd0731bad5f5e1458d2322561e9c02c93450f8627fc10580d32646372c19397d7267a375c34697c91baa143c8118011214d5f5e1a582daaf97436c6ea5323841608bc11582331b7a47f49918dd4a68b1e8c8958d231bae0b34bbc8dc8a25701cc6e482c92256370a4ffc28b1a4627fc1648dc901ce440c4ff82c90736) (ReplayFast.packedGroup 6 0x1ab46ec80132ee51f7628b8dd28fb304641d28dbc8da30cec1a08dc91b8e27fc98a44a3823236f41d28246856704646de802300260aca0b3c1672f510ace88781031b96426c1d58dc482cf00ac159849b02ce16446ea4321af1237220b3d0d9023236f410e85051e1a00ac159849b0af604646de816b020e0c840b387d90f710c8608c97bc8567091c1cd81191b7a00a406b82c7074a3712123c2470a2e1494bc64247848e3d843d484a31a460acc6e283211b92127c8b18dcc8643004c65b832106722374b1b86d11ba50ace2518d23048e3d843d487cb1fba05ac32482b31b9202d419044a38946374cbc48dc906423e34bc842b382d60acc0374649a2c20ace00382b2848f04646de802b002632dc3248dcb0fba02fc10e820f042a37546e08dbf023604742c8849b100e44e474f82471bb1201e1908dc9005632dc24d91390dfe37623eec1191b7a041c0b284a52fa1192608c8dbd020e008c10d92bd02ca15ec2528d23032212846e08dd31bae192419097848fb744b47b74321823236f402d816b020e00ac3ed833906760cdc6e28dcb1b8e086c040832120464364bd447c98f924b0a3edc1191b7a05ac0838023002603644ed80db01fe348c6e08191041e059427b87d99ec2000c41b46d18a0237643ec8dd08d5f046496b4321a00e40ec0b690df25850b863ed88492265046608c82e11bb20d1c6e283491b960d0c6e3911702320b846ec83471b8a04546df83491b960d0c6e383db04d205ac36842e182325dfc6e4833b066e0ce46e58dc71b8a0b843fb83210d1a0e84961432185c21fdc08c977f1b920ce46e2833b1b960cdc6e383211b9e0e84476432182325dfc6e481150676372c08b80d70056126c7b897c285c304546df81192efe372419d8dcb066e371c1ed83391b8a09a40b582e0848f5e846eb411980260c846e781191bb2091c6e597731bad0c8608c8dd90046004c35780d9064237140b580db0d9f0a2cb5d8d2282331abc37c8cb70026045408b8119048e372c3678dd10d1a44e44038dce8d9f1b3c36987dd0e61201e01180130d5e036406d83211b8a05ac284828b0f22348a3eec3b9268d1abe35782471b960a2c69180e701ca37243ddc41b1b811abe27f83211b8a04546df816b0d5e08646ea85270a460a2c6ec8dcf2722348a357c4ff0642371402e81151b7e01fc0b587bd20461efc7ee901f10ce16946ec86af0a3a373c34e92d509fe120a357c1151b7e01fc0b584ff0642371402e87bf10ce16946e88dd909fe01fc0b5805d0f7e219c811901f0d5e175c6ea85231b9e1a748c146af89fe12dc21a84312f66373a2d2c4ff0a4a149c2908dcf1baa1abc6e842478642371402e81151b7e01fc0b58217048e14342d284ff0a4a149c29087bf1b9e37546e888670d5f175c47845a5848e143408a8dbf042e0c846e2807f0232045c0b58013196e1abc34691391b9e1eec6e385a50da637546e8850f0bae5e023ddc16b04d20f6c7ff86d18fee0b8681282e08b4b1b4436987310ebe5cfc2d2862e8d5f1be4123450d8046004c06d90d901b2146c6e942478046004c6ec824701b6436435780d8848f376408a8dbf042e0c846e2805d00fe05ac123850d0f7a408c7ee901f0fba15ec2d18dcf0d3a122400b87ba8b47168cbe147ddaf860c846e2805d022a36fc03f816b042e1434811901f0f7a3f7401591231b9e1a741d082bba1f60aea286c117022a144c288850d1baa373c6e88f711e41091e6ec83211b8a017408a802300261f74392875f0ec2061412384ff0a26141c6ea8dd30a7218b2123cdd91b7e085c202807f02d600ac00e80230052030c3f7877f1baa091c28f96dd0dbe1b94a8482f0848f062410b802300260364316863104ba091c6e047dd8232045c65b866b0e6117963de884921990c8619083b51b96008c00985e501b6436406c8dd30a361464be545e58bca373c02f81151b7e0c841da8dcb042e045c08c8cb707761cc41cd807f02d61f746ec88071ba6140c3de8849219a1b446e34807822a36fc190839b076a372c2f28dcf0fba376401180132d22146c06c810326d11f7602f821700fe05ac0118029002614443de884910361a946e986af01b23a7c0818dc11b9243148b282f3219a0f541788dc68d5f374c28c97c28d4b1444bd88d232f5e1e522f2c321076a372c08b8119196e0eec398817b00561a9cbc3849b1bb2148cbe143218232045c0148cb7058e0c846e784b58d4e1abc3984321996e046408b8029058e18cc6ec868d022a36fc0b5847d0642179425a82191baa147c28c8dd11ba61f74bbb45e58a2243646e985150a3237446ea84350bae13568508482896b32dc31984b51a463764288868d00fe1e5225acdd908fa1354b854321996e046408b8029058e18cc6ec8023002603641908d232f6203f46e943218046004c06c80db196e046408b8029058e18cc6ec85110d1a04546df807f02d61e54011801301b208641068dd51b823a7c90f977682d700a465b8321096a1a946ec8807058e05ac6de8117023218ca0b5c3210046004c3528dd9005212d440382c70dea03640b58dcf017a041c2f280791a4606549b0c013264a059c6ea857b0c5a1914321835d02094b2e00989a702ca05b46ea857b0c5a1914be745e58642004c3528dd9005212d440382c70dea1a340b58dcf018202cc015801d0f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x149c16380d9073640d4107821b1b82372c0b482610c5901b60b0806d001e375417081671b9e04646de97b11a46420c15b8dc08903065483c42b7af62348c0b38dcf00465ddc16482b7243d0586036800f1baa0b841238dbf02ce373c08c8dbd02d615ec240816109463764bd88d2303223704322850d1ba2020c35244a3823236f4240816102c6003c6ea82e102ce373c02d816b020e21cc29380c31ec24b2a240d7dd02ce373c08c8dbd0af601b40078dd505c205ac083802909461204107821b1b82372c2d28dd908365dda2d2c527246d143628f97128947003c6ea82471b7e00ac009808300063744836851f0bce13343d68627099e212c84c448180b613dc3df90ab0736218400482c70d1a2322036c00f1baa0b841238dbf023236f402d816b0046004c6e991670a32370406c820f01fa348c0c8806d0af6190c31385e71ba2020c43187a3242901b60b38dcf02d601b2170c0230026036c86c80d90a32374a007c2471b7e047408d81671b9e04646de8029196e16040078dc505c20d14240839b058e18cc6ec84a313fe372416482cd1b86375c6918035032a51fa251c2471b7e0b84240839b0052003c6e28345058e32dc08e811b0c6645d46e380811bb21a3408c8dbd043a059c6e7858100b605ac08380230f721efc35288611ba623ac6e881931cda3702240c00f1b8a0b841a281191b7a08740b38dcf0b02091c6df811d023605ac0838029196e269c3e68861090240d404080830022371c6e884890d1a0b1c36a83b70e6112060b38dcf0a1a1202170c00f1b8a059c6e780230026372c35782e101b643644ff8dd31b92210c19c84819bb25ebc25142e19b96059c6e78107023236f4357821d0b0205ac81a887321b5003e3ec82e11b92059c6e784811bb21a742d281191b7a08742c0816b020e128c00790348b4b059c6e781191b7a041c19b833b1b8e372c1d587c9134d12061708dc9023236f410e81671b9e16040b58107067a1434439903509020eacbc18dc089030b846e4833d0a1a04646de821d02ce373c2c0816b020e0f6a170c2e12fb90f6e0c987b885c327fc08c8dbd02d608747f44269a2e63114244424782ce373c08c8dbd00b605ac03f821504d237242d289ff0d1a091c3cd8dd4848f0f6c6e5826900461694123811903665a140b38dcf05c25dd435b42e187b6372c1348dc905c2008c00989ff0902036408c8dbd042a01fc0d9805b02d6041c015801d0f6e1f5c2f2839b08320f54a8381bb023e175441b45e584d2201c6e443db84d237241238dc5023236f41d583da84d309a46ec82471b8a04646de821502d6004c19e850d0902276c7f48d22890309a46ec81191b7a085403f81671b9e016c0b584ff0a42149c3df8dd11baa218421a85810901169608c8dbd048e37141d28dc905c2091c6e281671b9e04646de802300260f6c6e585a509fe140c4f080d91d3e348c4698dc08b4b37241ed8dcb13fe09a46ec81191b7a085403f81671b9e05ac08390350b0243e46ea43db85c227fc1348dd9048e371408c8dbd042a01fc0b38dcf00b605ac011801307b61edc47785e510ca15ec2c08dc71baa169406c86d31ba210d425b85d52bb90f6e0b38dcf023236f4011801309fe140c06c8dd301fa3a7c69193171b810b864ff82691bb2091c6e281191b7a08540b38dcf020e004c1a483431b96371c1d583db05c217940dd850f0a0617546ea8dd30c8640fa134c2471b8a04646de821502ce373c0b5869d0a2223c41348dc913fe1ef41d586d11b9509a647880d702ce373c1238dc50d3a04646de8215020e004c19b833b1b8e372c134907107b60eac400857b11da1ef46ea87f721b21f5c6e99329037523c60b38dcf048e371434e81191b7a23c41d284a291e304646de82471b8a0e943dec1671b9e144408c8dbd042a05ac03f805b0f7e21843de8fdd048e371434e82ba8947059c6e781191b7a041c011801301b6436406c8dd30a3214546ea8f631ba1091e0b38dcf023236f408380230052004c12384a301b643644ff8dd31b920ce484d884321620b1c28a8dd91baa0e6c6e88dd70d223d8a251c1b3048e23c408c8dbd09460cfc1a28dc71b960e8c2f244a38946376403f81191b7a08540b5805b0366091c47880c31ec2059c6e781070052004c163839b06ee1a9481a89a7023e374c2bd8dd50ac2424a251c07f023236f410a816b00b606cc12388f101863d840b38dcf020e00a41a382c70736128a478c1671b9e04640118029002613fc288850f1bb237541a382c701b20ddc08f8561106f1574aee4807823236f410a807f02d61f1cbee4247836604640b3824711e2374c0d98807068a20dc08c8dbd042a059c6e781070046004c28d969101b2370490a80fd0f46348c3e1819126c123c619081b3100e0d1441b81191b7a085403f81671b9e05ac4788dd305921a941668dc31bb2451c69148f18366059c08c80230026040c4218246906f059c08c850d048d179608c8dbd00fe08540b5805b0bc9201e6e581b302ce373c08c8dbd0046004c12383470a1a201c27f850301b2374c74f9215020603f46e087a31b92348c3e1901703220e6cbe248078232059c0d98247068e14346de821500fe373c02d816b020e030c7b086af0947269c6ea85272595091eb42974d0d621cac08f4167848e059c3578dca82cf059c2518dc51bae) (q (ReplayFast.packedGroup 6 0x1f6a038c00707b237641458d23001e004c84d84ff0926373c08c8dd30a2a146434a8dd11baa10d48fa88610f5a06ec1648dc3006a189c0388167031205fa0ddc28b1a46020c16f87950376059a08cd0d90c4e4512003c28b1a46004c2f28dc5067e0ce41648dc3000e189c6e788dd04ee374a003c28b1a46004c0b3800703125bec1da81191b95189e1458d23006a45b46e8851507af0f5c6e945e587b237641458d2300260ccc0b0909f01b2371c0b48fff1fe21e8c2f28dcf0a221e422f2c28b1a465ed4037416186660a2c691801301ae13fc0b087911b9e2374bdc41618516348c007801302ce0584003885f03123f7487b817e87b30a2c691801301f60cf46e980d90a4237442928dcf203221843d6885f1fba407c04185271baa13fc86c83d91b8a01bc14593231a450f661458d23001e004c91683d920f2372c1cd88450f750cde19b81ce8b4737040098213041a37546df851f0f66179c31344a38a06435a16fc21d043e0b7a13bc33f0a4a09da1edc5231bae5e1419fc0130576426a19bc3d522c90b863608dd685770b246e181031ba6451c13b42b981b601ba15bc52b13fe1a8a159cdc7244e36fa123d77d1a4506ee1da877f1b95001e03180e51b8201a44ff8dc921b2374c05a80b301b6004c0b4884311ba05846ec8dcf10be1a447ee81bb28fe001c01a82b51b860b246e241bb801e004c2bd816d834a06020b3c9ff1b9243646e9801300d205a446e8dcf016a02cc6de97bd02ce16046ea90b100ca371434b83a50f6a0ae20b3d7bd1b7a27fc6e490d91ba6004c034816911ba373c05a80b10166059c6ea90b100ca371434b915b215a120a0b3d7bd1b7a27fc6e490d91ba6004c034816911ba373c05a816702c25d7c03286971b89059e42e88611ec21eb40b3932482d327fc6e490d91ba60cf419c83371bb237146e386931ffe1ffc43081691b9e47d421784a71b9905a669189ff1b920ce46e2833d1bb21a4c19b8dc71ffe3fc43d1833b1b9643646e9816902d606240388037093905ae00780130b4606020b4cdbd13fe372419c8dc5067a376434983371b8e3ffc7f887a30ff63d8419d8dcb032a452c0b3c00500e1046608c8dc513fe372486c8dd301b6004c03188431bb21a4cb6287ff10c20d5c0b0c01301b643646e989ff1b92210c6ec88dd01b2373c28a91f5086a374208cc9ff1b9243646e980db0026019419c884321625f2a083c6e5063d03ee081884280db348c05a80bf018203ec009806d067a42c207dc0652f4901b66e08d231b92041c6e280fb1b960584321839b1b82348c03680bf09fe004c65b862d0c5604642bd87630baa15648fe8dbf2ed21f143e587d71092206c0dd90cd07aa371c80a964e82c3348c0c897c4823313fc9a08dd10a124b246e740fb9b82348c0838dc509fe01b408c80fb268237442848dcf0d5a439207dc01309fe18b42bd806d032202d400791fd1b7e03ec1ea88d508323d841d783b70f525e7208cc0130a71041e05a80bf01823fa207dc0bf09fe18b49af857b0baa4ce446a406d868e0d246e293171b95003e01581671b9e091c6df800f09fe143c28485031baa37446e985e7099a14ec9a0400f81f6003c6ea81691bb221cc1708161023236f40b5810700da370410783da80db059c6e7806d1b8a008c0b48dd9001e3754a828dc90516348cbca8fe282d303ec0078dd502ce373c0368dc505c205ac36740fb82c201b46e281671b9e04646de816b02d203ec15b8dd90d3a42046e5833b068237246e386ff1ffe374c3ff88612466584c6e884e31b9903ee06b816100da37140078dd502ce373c08c8dbd020e02c486c89ff1ba63724159833d066e05b46ec8dc70f961a7407d42b782c201b46e281191b7a05ac08383490686372c6e3821b075642a20b4c16100da37140078dd5048e36fc08c8dbd02d6041c2f38dd1010605a415b8dd90692372c10d908c856f091c6df800f1baa179c6e885d502c201b46e281671b9e1a7491c416981ae05840078dd5023236f408380b121b227fc6e98dc9056605b43e2886502d105860368dc5001e37540b38dcf002615ec0b090d913fe0b846e98dc901ae190c159833d066e189c6ec8dc70d3a4b0c984816882c3059c6e781191b7a15ec0368dc5001e37540b58161041e370414585a51a465aec6ec4161823236f40368dc5074a04646de857b001e37540b5810702c2376443985a52f9e13da0b0c16100da37140b38dcf023236f402d816b0d3a0adc811901f20760aea15bc00f1baa091c6df80230026020c6e8851f0bce577406c4161801e37541238dbf0026035c0b080831ba2179c317416180da371408c8dbd00b605ac811903b02c237641a1979e82c3059c6e7816b0d3a0ae2036c00f1baa01b419f8dc7010205ac19c8dc913fe04646de805b068a372c10d87bf10ce05a406b8107002605846e083db0af618ba0b4c2471b7e059c6e785d50bce4e6c6e8416180da0cfc6e3808102d60ce46e489ff023236f402d83451b96086c3df886701ae003c6ea82471b7e059c6e781610af619142868f511ba217549cd416180da0ce46e489ff023236f41a28dcb04360cfc6e38081068e3764064800f1baa091c6df816b020e1ee40c490c32eee07147a58dd280db003c6ea82471b7e047408d81191b7a05ac08380230052004c65b82e102c201b46ec863310e6) (ReplayFast.packedGroup 6 0x100403f926482333fc43e180171b7a001c007825713da43b41594071aef6001a035c0171b7a001c06d828b1a4603fc6e0820f1fd1003600b8dbd000e03fc6e0820f01b60a2c69180591fa1000e00b8dbd000e036c1458d231b96086c0018dc901fe37040c8800d0d723712006c0171b7a0a2c69180070006372407f8dc10322372c06d82c91b8600d447b906d001a5eea001c00701b60a2c6918059002e36f46e5821b0006408c81d88630f4601ac6e283ab0c9101ae03580171b7a372c10d828b1a46016400380db0006218c3d180711b9a046401880351b8605961368007019203141458d23001e0b1c346802f2c8a10dc6e88f6d1b9d046600b8dbd1b96086c1458d2300b2001c06d8003202501c61458d23006e01c2001c06b1b96005c6de8007018a0a2c691800f0102020c001800d1b8e374408c8dc304de46946e680710f461f0c0ca914a80e3001c06d828b1a46003c009816120da3a7c03841199b960a2c69180171b7a06541458d23001a005c6de821b000e036c1d190a280d7005c6de8dcb0436001c06d80c50516348c007839b00d637140b48081010600346e38dd104ea05946e691a51b86046474f8dc10322428a08cc0831ba2001c03f8dbf001a000c1cd80171b7a0a2c2958119020a05ac3d187c3257a15ec24f8dcf134e3754322850c82d70a2c69182b9000d05960b4800d00060e6c00b8dbd0436001c06d828b1a4605946e480ff1b82064483e416582d201fc6df800d0736005c6de821b000e0a2c691800f002605ac74f8dc10322059482f87cb03b2212419b416b8736005c6de828b1a4605ac3e1819502c905ae1458d230f4605820b4c0171b7a086c1458d23073604643e38dc8817309b48fd406b802e0abc1de4017802e05ac6e2401780d602e40b48857000e005c0818dd300d615ec2819795090d05ae003828b1a460aec00b41698f46001c00b80ff1b82036c1458d23033641e200bc06b002e02e62cc8dce802f372405c8dc5064a01ac2bd81690f46215c7f89795056a005c24241698516348c00380db001e004c0b4900d02fd05a66e480b91b8a01ac2bd839b02d216546ea4169864a0a2c69180070a1e05a41098dc11d3e5e2c3248009225e1ffa0b4c00701b6091a05ccdc900d615ec00380db0516348c02c800f002602e40bf8763076a0ecc6e5832702d2373c0b587a32f3a5e6c0cd8dd51b82143c16f8e9f212e000cbc5416b82d2373c1458d231b92004c00780b902fe0ed46e5832700d615ec00380db00b2215c8338dd50a1e0b7c9bc41698b3201aa05ccdc900d632dc0ba80b91b9e167c2d38fc32fb502e60c4800701b60a2c691910300d605d42bd80b91baa0a2c00380c902d21a34bb841698a1e215c24340b9801e4502035c00701b603141458d23001e004c65b818703020e6c0c481a700d6373c0b48dc902d637141da83bb0766372cbce87a30f52210405c882f07a205b46e1826d23f63734170915882db06241cd800701960a2c6918013103216746e0825d0c5905ae0358dcf2f2a05a46e483250516348c0358dcf001e004c0c38181034e001c06d879082d301ac6e7800f0026061c0c081a703120e6c00380db0516348c0b48dcb076a371483c87a31fe25e548b5416980d6373c0078013030e06040d3839b02323714bca800701b60a2c691833101fe370410887da8233001c14582bb1a4501ae0078013030e06040d381890736001c06d828b1a4601640b6849f1b8237342508dd3020a403c9a487a30f4e37444208ff11e42168c34681191b965b040358dc52086211c6ec4119801e004c0c0828b1a46061c0d38189000e127c0b684a1020a4d246e88dd70b46373406d900f0f463fc41cd83b51b8a3f5495f8dc70da63762003c0070232374a0b0c0372f15001e134816b1b9e019c00381611b8a0c941458d2313fe0164009851704ee03641a18dc7010205a481187a7037505a613b816b1b9e019c28b801301b20d246e583431b8e05846e2821f042e08440b48dd51b7e37047ea8fe503450ac61078dc084ef3764bbf800684d305ac6e782691baa1414bd4426982d6373c2c897a90516348c05f816b1b9e001c0b08dc50a02374415b8f208377458c24e416b801e004c13480bf037605ac2bd8181034e061a134c1611b8a5e5400383250516348c4ff879082d706ec03182690a1205ac6e84269800e05846e2832513fe091ebca826882d705ac6e980132016001c0b08dc5064a0a2c69189ff2d7637646eb83430d2e371c7ff87ff1fe221843d18485001245820ddc00702c23714145824682d7001c0b08dc5064a0a2c69189ff0a063a220b4c161074237120b3c3db1ba905860b08007068e5f620b0c1191ba601946eb80070026036428d907282335e24003cdc9000e375a038c8451b81001e1458d230026001c0388dc500ca0cfc1648dc30232373c3488dd901f60f5a08cc28b1a4609dc3ee4071800e004c34986971bb2373c19e958a800f001c03180651b7a3714038936d000e0a2c691807100ca018c6de83bd032a256449c4071800e019c032806326e6501c003807100ca0a2c6918dc500c636f40ca83a512b2245a038c28b1a4601946e2806302ce36f46e583310561001e1ec8dd90516348c009800700e2371435a833302c2427c06c8dc702d20cec7ff8dcb1fe21e8c83c818902d636f410d83ab2f6e))) (q (ReplayFast.packedGroup 6 0x356437d8d5a89ef13dc71281991aa913de0c781951a790636698911d0db20b6c16e828109ee06342a08f250dfa3c3a2a0c6fb0dfe3c4227bd42b09ee15046348599192e535c64c45998c2214bc62c45418c2e183c61f918d17a5143624283bd23b20f5c11096250061121619b967f077a043c28685410fc207cc0fb84270ee61dc49a084850ec64764b1a91df1f860dcc323843f2cc2053402980510b3112162a081f3064214343f09341067e0ef497685d30aee0b1479084ad0a561214634954f0afb321c3088c988a831434087832125da0ef40e8932703aa08841b98423067e47641e084270ec21e341648f210ba644942bb84ad0a5613de2428c6909ee553c64c44f7879a545a242c6170c1e3234aa78c6886430c8408784850642043c0d984af077a0abc2a081d103aa035411083730846109c8ec83c10ee61dd4acb876105920d64b4091251f9e13dc0a9802100a6133427e852b2a362abc56086ef241d1506190850d25da07cc0fb84270ee615040a5814d00a601449a0857d0c8e1666250976e8afb0cdc8ef85d28a830c840f9842726821dcc1de84230a1a043c97681b3095e01941578337058a0af416483592d0200bcb22912509ee10fc8ef9597095a14aca8d8ac329e62b02286c3bd0a1a12740f996248a1b043c242c78d0fc250ea190c3bd064212143c682cd084912161908485093b0ef4b1282212dc1121619083bd00ca59fcb12822104ae07d416682c10596109406c87730a420c7c24281c304e9121679e86d886430f6c01883d723b2565c25792ed07b600c41eb83c10ec21d0c19b91d90ba614341908579089611a4237849d036612148cf8540864318141904275a5da0f6c1eb91d90ba6074430282748a834bb455e93bf1575143601883db25da06cc25783bd00ca0cdcb3f87710eea09d400e802b06ee587cb1683c10ba6565c3a18579089611a42378485093a467c54b8ab7157a2aec29794f2893b224424e886f158622f454f44f7957229a455d8a550506279a24ec88f1122236c437876b1ed21b0445e8ac0890b2ab45578a950a5e546a13ac3db25da0ef4032833703ae0dcc8db91d904ea174c2bc84712c8900c61ed92ed077a019419b967f01aa08847d684270ee21dd4240803103aa0dcc8db91d904ea174c9c984710af100c63ba83bd00ca0cdc03592d10af2174c01891d9091a191c04f859a890300ac1bb961f099a32e42e943db8f1a4ec43f0878d03a2074c1bb91b70782109c212871d0c9a1b3488e43d9845a56321ebc3732ccd0eee1fe8118867f0cfc72e81951b010cfe0cd81931aad0cf67b2862c866f1c9c39783c0831b3ab46dc818d1c850c9610f91e28643109cb77842485c332ec9fe42df8d7a196438192850cf502e603280b88577164429181a685731004a3442b788024dea15ac6e90d110ace2a595cc85631b84177928b22310a2e25396c6848f1b8c12342778e664eec1c48572848f1d7c3938b2d23a20704123426987f22eba12ed5ef036106ee8e781bb2bd9091eb6e862c8377596ca9541a7846618b20d1c01d027254da0c8c6e505d21b720bac4c3223505b61528151072d05ae05280f71ef905a606295270202469427c41678eea1dcc27984fb02cb03dc05241198e6e3d02081c6eb2c2103066348780817f1cb439283be817b1ba414e930c80e30d24910406d80da3c0c17d8ee880db0c0417c8ee680d71dd41044031a1ce12b200bc6f90a421b72009c09f2cc9003625e80078dc6457a002c4eb0fe9000e00b8dbd001a5efc003835d001a0e6c0188dc50516348c0018dc906520c8c0028dd91b8e373c795857d0d564b7c6e8400d8062371400b8dbd0516348c0068dc10322000c00380db001e004c0368dc906460c9c6e38dcb04ea41e403587a3211236fa036c0311b8a000c00b8dbd000e01b46e39641228901b60368dcb0062371400b8dbd0516348c0068dc10322001c06d800f002609d40358dbf26462012036c0070206374c0188dc5002e36f41458d23001a37040c88003018202f406d83352646376483687a30fbe4c12035c3eb244e47c40eb85fb206d00c60068003001e004c198832b1b96371c0188dbf07d6489c96c81d68063005c6de80070516348c0068dc10322036c918400d8006001c07f8dc9064e372c1918dc7065237641928dc5018202f400b8dbd0516348c0028dcf001a1e8cbd6857b0b0216946ea400d800e0a2c69180171b7a036c240400580060c9c6e583231b8e0ca46ec83251b8a030405e80171b7a001c06d80cb0516348c0078cb70d5a15041d783b72b0a06542bd979d2f5a1e8a001c0171b7a001c06d828b1a46000c05f8005001a3a7a002c003051600c40038105000a4d12018c003017e005c6de800701b60a2c69181031ba60036bd280051b9e0a2c691850502cd001600b8dbd000e0a2c28185110a1e374c74f8dd900da3752001c0171b7a0a2c6918195002e36f400282b1000e3a7c001806b1b8a01c40068320800b000c0358dc500e200346e480171b7a001c06d828b1a4601647fb8031000a00dc01a84f71b9a370c1cd816480e3001c0078013196e0204041807f1b8e37446df827507d6489c8f881d70dca178c20f903680d70a2c69180171b7a065400180171b7a001c06d828b1a46016465a806b1b9201c43d187a90f5604643f7881b1b820d441078de110c6) (q (ReplayFast.packedGroup 6 0x17bc2f88f550e561b7a7f8c5f50c3a17ba7f4c51122b13f9610082090bf65922191c0810646408a7b1c6e91ec659b49454fe385d2264a7eec45128b649aa7edc4f920fe13ca7eac521259d3f4e17386732cf93f4626180069f8b0af416b427f8ce609fa7dbc74d0c1e1e127cdc23d1f353ece2a491be9e973d2c46c4fb18a5e1c227d4c46b23653e5613a8aea9f1b166c017867325613e1632b88d09eef14842664f639ec61a0a7b8c17b023d3db637b915e9ec746b4154868a9ea306d42a48f95280118662cd8f508a1701fc2eb850b0c313d86146829b005d3d463b18fdb2ed909d613a8aa3025e29a27a5c87924c53d067a096ff0252049c5e74f419556291c0978a709e6f1bbc2d14f138e5a0ddca2b4f0f89864c7a786c60b28b13c0e0d990449dd33cac163834713253b9e92e838e9dcb0ffc1fd8baa9d5b045ca254e9fa78a3a7c57647c98f9217c274fd3c507f62eba747c54b0c2e160a746c4072099051e2038fa4826f04dc0a3802e91e30404478489787fe225a08ac3770229166615085989d131d3ca3e4e758e7e5d4a731c4bf27b537861078de09c87142497e47b780c21eda714c5032209387e30195ca9c3717d4b984e0f80665ae2466c75f1199383628a90e69c1317dc8d146af83f21aba35cc1f30d71377e03e9352845308a47e94ddd8ab259d2638cfb118e137661bb962684e71cdc1394dd78e664eea6eac74f1f09374e30195949ba31ce4add4dcf87fe46726e6c01d2165372e3a096349b9317e4a974dc786ea52e24b9c6d70dba14944b94dc58e661ce45f04dc381e64cc26e0c0511f5136fe10a96509b7b093c2114db987d6031c06496492176043c81b4d9f8e4e4d9a6c0c5ff0dce14ecaa94d5788a24ee26a0c6350bb234e629584af2ed534de1a58d338a561c22692c79f0b45348e3cf96e699771844b4f478fadd2108a330c6590cc21e3a65cc35d2ce132de203940c996b1bac1f6943d2a0d3236305943098b318442039030988b183cb4f4c3f8dde210a58dc54527b20cda4ffc35908450cf6113833c93db1cdc8df49e19d1a1daa4edc1b52ad1176e2a492630bb60484ad149a7853a5b2a4acc7831eee1c1a47bc7372d3123c628d807091df21e44fb45a78522169a476c4010f3123ae374835928c1235640c88d39e560fba44bc12f03d5208633e8821103521ce03e805901ba4c1a0dbd14b20d206da431c2130422485a430d6750992036442fc6232c452176200808b1e6e0c32424c5fb038e54da423c4c3269a15840aa805300964a7a422c6dd0dae0d0c37c4843912e1c0a41bc6ef05bd1eee3dd8ddd1bbd20761578ee490370d8c1fb838e90330d1416347f78dde1fda403c04303612016449888d11d222740f2c1e50c6d20063078fb88fff103c1b989ce8ff71b8434547df880e2db23eec55923a11f6e5ac875d170918be14188ab103a52f433e45e78e7204ac2f38739025644822f3c719237d162e2c587710eee1f747aa83490fb60814293862f0bce16cc9a0969709f1179e11981a72bba14fc2f3931e8c5f162c39f87770e821f747aa83490fb60814104810f0a4e18bc0d395dd0bce441c2e68159240e007cb4591f08c5f162c39187710e7e1ddc3a087dd069208cc3ed82050412043c293862f268240fc88381c722ea10acb4d8f3d23e23edc00f81588c5f1cfc3bb8741021e08cc1a485270c36075c1f59107099a16dca12458b8fba3d541a482330fb6081429387df0832071c1f4862f21f21d7c8a6858b0e611f7e3ee8f550a4e1f7c0d3878d1f7d1fde46387868fbf1f6c1028209021e103cb2487dd1eaa43e48a692af075e12549b947dd8fb60814033806504660d2429390f921e61d7c3b0862f038e10623edc5fb0c024d7a189c01f02a505ae33281750dce1a2c94f804d062605aa3ecc8f9106a2234ae483de8f9b10041fd8b6c8f971cdca2847c9839e075411685ea8f8f36842698d9e8f7b379474747bb810a377473183011ce91ee6bae87b9025204bc53747b99552049c5e644898a1e160424447b781f24aaa3dac2050096080a3d9c051009a081a3d5c113283d1e6eb1283bc8f2b1b943f94791a35a0a9c15a46d187f63eca367c10f03a11ae6087822103a11abe07986a58096029a351c887113e2bfa34ac7412c2e1cc2344c60f25e1192631b93df0bb10c7636e831d0a424b42321c61f2c45189e37193008bcb00b41788343267d178e33981748b4f46b434345a58dca0ba418e45a38a5e1c0a08ac40f28e204541e0459fad2a528c8d6928b2a691676b0b83968b335d0c7e2450d88ee4cd224ec6632aad12163ba84fc89033c4c89243db892a0c821ecc711237d0c8616286b4851712549704289805600840a9427584ea2c6c0938bc684eb04a40958aea831b2e342978b7081ff01941a3947281c7147c90e406d80da383c70482f51c1900c63b98424801f1434242832125da0cdcb3f83db0ba61cfc007849d1a6200c47b2826303a203fc82c8480801f143424283db07b24bb42e9873f064206cc1de8065066e59fc0ec8fad2d8e181414584a9087211a423784711a6200c496781f504ea1484b1681c3031a1dcc3668425059213dc2cc800f01c606646a340e38332352c69282891a99003e711800f1c36387c714833501c600ea2ccc18f001e038c2cc81951a6516660ca8d411a7234dc19a803a8a83) (ReplayFast.packedGroup 6 0x18400d8025018a241615682d6818b548c1ac801b018a02a4044860501a2018c030814f1f5a0824b3c841b03f648d427484f789ee39bc1e596a689d327c449f8965228e245a0eec999122d02264f8808909d224fa044c1dd2a460d644f884e912162414200808905020a841a789348113077404489f10046006c491839889d302244f88023003613a4491c5ad02a9077600d802313e2054c0ee893889d3033406289550b66098a0eec9f11222006c01189f102a60f344f8952300ca018c8ce895521f62612044d52306b202244c089ad03ba0f344b541dd8112456c4c0806300ca548c00d802313e202240a989ad12aa106c1de806109d219340628359014a248c0018947131a077416b49478116251a4c6c98d079226ca4d6c98113e20224488c91113335ab40328063077a10144f880672ce62662488d0cf1221260600d802313e202240a98939935a27c449f952300ca018c4aa841b077a363a0eed52306b2006c01282ad25d6255439e911c8113548c4f8806700ca018c0448fad23a60e549b981dd127e28244e98a2712aa058c8b9841b228a3a2a0eed52301120e640328067072a4dcc14091d31f5a27c43998f731272106c0ee9145122e27244e68f3b137d24e6a91835913e225549d6890b126a3d6449c41dd80c2419c6ce8e370332245a044c06500c60224a2383bd224a5aa4202828103ba257e51393191459077606680230112019403183bd081e073c97287432a464494140841b080a5aa4a238f7300360314a918359014a27c403180610ed6266446c88ab12be260493c8e5f03ba37b24c0c061129706540c98d82811327c4044894b120a259490388db13e2548c1ac890b0e6623b24b2c9f100ca018436182d7054224d24a5c089220627c4011801b02aa548c1ac83cb129625bc20085770b32415c36189c8811327c4a918359127e26044b28a0913a6058c4f88023003605542b280c52a460d6405280631b12066c8b291611bb615dc0458e0f22c61e944288089229145864f880cd018a45828b2c0cd018a019c03191611cad458e06680c51c7e45862df82629b13019403180611a920e846c4841b1a8a16fc11e81faa29310bc22b50fb88360ef2511c54713d927c6032806105ae27c4150916493e327c4a9183591302019403082d70502019c00d8025144e0ab439a916112ca10042e3916313f2151c47691bf115a04849cc839526e628b24fac06500c25aca4f8d52322ca17342dd85c70696019c032806105ae0a84511812113ea5aa435a86ed13e2236446f88790f3e43ec4fb918c93e31bb40fd92070d8627c48288a02a1f7500c50149f585420a047b989f511b243ea4fac8ab10f227d44fb8a03273228127b9c2a10d86460a511c06500c20b5c15085c722c217340fd85bb01a203340338063004e006c7d681b1072a440c11b872f26e64524511863d0c6e48dc29596b1095a17b42fc847a94470a8444f8f7311b61b0ca098a22937f0f2c9c089be93eb27c49cc89f4a43b1b8c90ac5ff23b92586a57868092bf257c9cc8960a2cb17348b2519d87960f24488494792960f244a3501b8f1a406a4ccc999127d0e5e8ce8396a40f440c3b551fd87f6276a8f8c60f0bb5092637286d8848b152447b40b1849202c4122516180c6018412a9160a32317dc8c851a38baa13328cfc08300fe392a719c5811c6546763978578a31b500c4f851838d82288a8b9c6c30d7a28b28b5c44b0a5620da8b3c0a30dd60c7a8b2c5bb09d1458e2e885bb141145860a081b0a2b716b42df84e8a2b30db4ae7514d829e58fcb634ef38b72172c2744e8380ce01940318ef31d053626032806300c236241d28d4ca28f45148334e3f80c6018471f8d4f032635e28a2c06500c6286a833c06500c63bde8338ef6a283189c39591d08cc3197c33051338cb21af433d512f8aa6450a896c2572bfd448e3978de522330bbc1fa511780a6556a889c73527f54416a588b4f08022bba881c7490e9626fa87dd2b30ed61d2450250f787f20fec56f50e78dae1b741a1964e900f47cc40350df8dce11d4301931aa1b70a04b6550d98e7a54049f550d78056008c7d690e1224943360da960aa0e7545c8398bda96c72d1c1fb8b62a18b327c3078ca4a167022c001445989ae00f421784a32e1211626fac07d010637d2808c07f202142b61949020a1571f144288458a1531cd439b8c809c17020403e80831c15428e7968578a13f55b4b44502180be14448104fb387f63eca6f4c7311bcb15842af802e8f7b37943de909f1bd142863ba842aa13f135c750421d82be083cb6c821d1d71426e33290999eda211284bc1910a424652849cbe710363122846c3fb07ee2bca75ec6e5276936a66d48db69c8f1b9433982e70db139167228215041e086c7584e459c8a083410b8e529c8b391c7224e4f9d7a39841068e4e9d7b08541078ebca1130ba4046508385320e62840c1cd20ff158408f507d84560fa470c50738c2e2f4a838cf7d2a9a4742836c73f222541a6306854b20c22bfc2c281b3046e057c11a405b80b601747385067874a3a2a022c061008a5bb282fc1c90c4616d2567c3f7159d40fe0998200a06f0f24532503597224c645c950258ce2132c36f4ff189923fc280cc4012061405e2008b62a02b1b0c2978b8aa0273cbc638500f8d865252806cb6116a60f1c52e4ff78992)))) (q (q (ReplayFast.packedGroup 6 0x4a6289bca131ba525ae303896a8fb30fec203968d0c1e06d43ec4fcb844a3f2c131512389961b5a88ec0a30c0e0812888c4071e5e20cc7d2860b280206cc498510f83b64112881c611242d43ee1ac90e18f1a49ba86cc66b23fd20163038804a19f1bd437b80d8a1971bd4969851d22bd25862258960a18306d4a6650b18506206a851c35d06ae03621cbc579072e155c2aa82a5052600ba17ccf091e220be470b509f832a063c69f508b81d245b2833c22303090c5e02783169a5306fc6c747bd8f7a0654011c0232622134426b8d28a07f130c92d4d379a6e4bfa805c22f0b513fde115950e9fcf098406c4fdf81ea02aa00dc01b22453e3600d90a293cb006c4f24f7380364f226f4c01b1bd1379600d8de49ec7006c84f4f61803643627acc01b1f19370600d8dc09eab006c7b04137803604da7a3c01b1ec53cee00d8ff68c33006c30c4973803625ca789c01b1e25218600d886091e3006c4784cb5803632d2158c01b0561167600d859c8f23006c3c840e38036038a3d5c01b0f553cb600d934a9de7006cae9469580361a52009c01b00253a0e00d900a9d03006c8fd4e6f8036469207dc01b01f501c600d80709cdb006cbb6431180360c42728c01b2c5938fe00d97329c6f006c8d64e2380364faa707c01b2d79377600d96c29ba7006ca944d8f80365a6a4aec01b12b9362600d95048b3f006c2cf4d27803659920b8c01b02e1094e00d8252945b006c6ee4a278036591214bc01b052d284e00d91109413006cb0b453f803614fa2cdc01b0b35281600d8dd29407006c84549fd803656fa4fcc01b2a0d27d600d950893e3006c8e549e980364e4a4ecc01b2515274e00d92aa939b006c90049c98036488a4e1c01b22dd26fe00d8fde9373006c87049b380363d524d6c01b221d266600d90b081b3006c06c4539803614e2017c01b005d263600d8f2c930b19643a995d890430a0c4104981a27a17ba4b7d2850b4525ae00d80a323264bfc8a78e6d040d259636195b492bf1c5493547f38dd61fca402c0a3229e081c25794e08353181c0d441e185ba1b620efc60d03c2498c7d3887703be56da0f0c1e1100a54e24aacf8b1035251e0518206927f1bec26c4935914624da496c60b270d09ce139838e92530ba4a5481909247006c0e3925b0996542248bc0ad251201343fd491193b257b2485c8cb07d62cb2482c5272181232e37184c302ea1b6c33590f88f8f4744b6f872b0f8d219e9c686d327151f1e2fc84c302ea57042f7476d8a5e114416f45a7803637949d3802e8b334e34a3a86cd271513de39884e98036432a272c13505fb006caf141fb8bf2431a0eec01b051e56fc3388de88293232c2d140d18bf2130c37191d10bde3d1c2b081ce819f1b943be40cd90ce12da062c01b0b4d02260e1903e80cf1b9c329406587d6074a031c01b02965872030c10d0301009e7f3818080471f1c693401b80363bcc00d80230f1655541c940238046006c1408ef300361e2c2dc9283140a1db450180258d7a0522011c02303f6549400d40238b96006e03384f703ba006c062802709ca11ec4f8802305fa0564044952306b2033c0128599084e1dcc030915905e25d5a030c01b13e2031401182fd02b2019403183bd09d213dc03080890fc207ec06880cd0c560cfc3078a130796270a2ccd52303ba006c062802709ca11ec04489f105fa4c4c20e8ef880cf1664a9189f1018a0344067806700ca193c879875f0ba516660ee801b018a009c272847b13e2008c17e921d02b113dea9180c513e20bf498984e503ba006c013847b125a0222272c01b13e2031401182fd13ea056217ec4e512aa242c27282fd03ba03140449523004e006c7d691d312aa11ec303933709d213c488644e583ba03140449523004e006c21084e523a624a423d44e5811209640fd80632a46106c03283bd03ba034403084e508d648d427b890a89cb548c1ac806500c2006c012890485fb548c1ac806500c2006c01287410e7a2412037c483016a01ba0eed52303ba0bf448b808904b2108448887411df2544a0eec9112a4627c41a5806700c224fc4b281dd0e9612b429593af0e110bf617e89110b320314044952300c6018449183cb0742289c4fc84e51a9e3534228841d13d224a6371930a89cb01840339523124612b448885990796289c3a0808913e2018c0cc819b126a106c21082591d163a0c7408e2323ae544c35e8037226e13946f189291d0924d6a9180c5122216644fc8a270e8202240318e3f1ca6114420e8ef913d1248e4888599124624d4a91806500c601841de91252d52101420d895f1ee624e66ac819b1cbd24d6a9189d3122216644e486c3018a26e43a0808900c601846ac8e950336114472f89b3125b108477c42fd924624442cc80892a460d644f880cf00c200941d281dd031e065449689d313921b0c4a58d3f083607cc89b936505e20bf20eec9f103b90bf61d28923122216640ca82fd125b019403082d72a46018c1de96a9080a106c4af8f7312950bf6a91835900c2274c4e4896f0d8634b46cb82fd069d248e032806113f9245e0328063122e066c0ca8e50922f019403180611a92064c6b94911803627c4062802302b20224a91835900ca018401282d7055a242c4aa842104b224b2485c9f1122224fa062c089018a45348ad40c588d211bca91835900ca) (q (ReplayFast.packedGroup 6 0xfec5a1428b8ebe0a2a989c3fd08022b82988c7490e96305a985c3cb15894c261e68a80a50b4a1418c530781e60c6a836c6eb20d9201e33194e4828718142d8814304aa08244038202a60b05441ca530182ae000a97ec12f00053b9e1ff8ee6a5e317d43e452eb9bca072475f52e188020ff457152d587ee0ff45b4446588ca5cd2968c11102a931b604d84f898ab363ca494955809a014410442bb92aa1e6208ac11512fe0aea594c5572591045608a82bb26e20a843608b2925862f32594d2e10d820aec8d9844b26e20a8c15086e129461994b72811525a22d445eb854708c2490c20083f915e22ecc2078d26822b0f3436082bb165231541fe83f72586045262acb290d824b4415d91b325862aa4636846b18aa4b542e68c7aa5ab1ccc789c61124e92ca636082bb16520ff41fb83ff0cca1b84b7294a325862b745b5859f1e26070ca374c87853a4b5a594d2d125c21d1415d91b308961b84a5186c10b3e3c4c96a8ab302de522c3e58c87024204bc3b48b28a5c30aec961c6e10cca46cc39e84378ec20b1497084371bb24b0a972c1c305614b5e1ac927ea5ab151c96a92430cae503a96ac73329194b4695882ba822b2de414e8114a5970d6480d4c3babea167a08ac6e90d1611cc08a8c3aa5631d8c39e86650dc24dc48d992b12dca528c9648e6f1d0210ec1b990e6a5930a8c148802ea5874c34a5182a3005d4afe3709350a55710541de528b94064a2c25641158dd259b4b7192ab0e4a045295ec0c901ae150a7ccd2351f32150a959c61f0ca94ac639e86652c294aae4ec8e370d0505ce20b8172a44f105c913528b9e4213d2942d467063549e66e4862ca4df0ffc09789eca4d706cc20081ea9e3f151c308904f127626a4090815f1e3d49969108fdaa4832344443868f248149762fa877ca4733ef41de5237803a02a2919d4ab192d48c612685fb03824a8242fc55910bd48b613e86daa44f09342135223ab2e0f348395221818e55fa8e6d1cd11f1487e2f587790e6105ce0b983bca40f319c9815201a58212b21d9c72f076616a28fed0bd09592cee1b58181021a0e520a8c151167547ee129813f03611a9e39586a70b5145962a9916485771b0c15d51bb821e07528d7cf2109593e6e1b9840f281651c2190c6050e5e166c23891ae85770c842d982ba967704f401743218d823e6c1908b3b05761b0464885cd158a46ec5f491b1171e10042df8c7f11ef151c47b51bb8d8246ea8cec35d084545b603c974a9f371d8415d916d058a56f42e68f9b234945b619082bb22da46728dfc54b0c2e47f24edc54b0c2e276a8cec761058a56f47cd94870b7e4adc8ce91bf14da2f2c5d8854707f623da8e5c3cd154d46fe1ff83cd14462a9a8cecaef14870f34521516d8b9a0aea86bc3772d0d0c8619082bb0e8a1ccc360878d04b2109c2158405081e105420b8359189614e45c7938707f25692190c2bb0fc2406c19d841706ba036429c8493270e26cc190507f8c3a13242f542bb857645b23b4c1c520fd156e43c90ae85770aec3b4836b0e821b047d690d7224a04840a589b9029e56f463f919d19221d8c2ad84f6a33b1d247f2c9f710f246723b4cfe50d821da45f491bb879a2b123b4c769235b19ac8c151739d0212b23b4cfe50ed20aec8b991a595620f345ea5173ab7a0b143b0874922e62ec4308913107f22d3c1ac96b71eaa0ddcb0183c3080a043465d89a90a5e08dc8c98bbea2e745cc1e68a8ca2e71d241fb9130a2df04ec0174fe58ed20aec3608fe518962fa41fb8745226216ec64851658e7e527486e51318c221ccc8b24fe5858a1d8412a807b2e960b5c1ac91310e561cb438f866f017e0f0c86e939702de04fc7f2513180f645ba4e7c13b1f191da615d94710366103c98783730d82521c5f48c9d0c1e1d1436083cd215e2b1444689cf20c2324215dc2bb0ed21b04a438ca28ed30aec3608769290e2cea3b4c2bb0ed21b043b3873322e646c47af91e9050244c45c79471236e043c16e9163056e4a047b490af0c16183c64e85f90abe46ea898cf5f053e46c43a083730ec20b141e18dcd05fa3cb48989672a2e71da436083730e66521c5f4840f079a0ffc56289cf22e632428cec611215d3e6e1b58fad27c6458a15dc6c122da1da47cd8b3b0ec219ac16291830d6659cc59386ed08fa184474488fb11fe221c4518e8f0b06162449b8b2f0a8a057c58a91d105760ef27cdcf9b22d946366ec963ca2e718448b2c8a5215d3e6e36087670e6645cc8c691650e5619ac3388c4b158a2fa48b183fb047a3eb4087813d18fe3e6cacd8c9d165a3da28b2c6c122ca460cb8c8be92c2a0dac9588e64a3070b14aa05165a3061d8416295bd0d6645943768bd514da1844a198e88a2e71b043b48733079a46345628a8d0cd60b14b39849522e62ac28c6d19d0cd646328cec07b22de46362dd91838d821da43998c4b192245ce308968f215d45be3b082c52e961acc1ab835d0dea45bc20b80d89dcf151c0978ee70ad545be16c83bd06ba05cc06c516d8d82328c16295bd0ec219ac35986f50dee45945f183cd157e01ecba5835d01b2105c0b99040a2cb1d046ec916393fa44928b0c44b20e1456e8f4836d07260a3c14f87410cd61eaca504d33a42e237c305879f1a664e1a8acc55b1de509861308fbea28f043c0aa514588960484b63513d8a5e) (ReplayFast.packedGroup 6 0x535c6eb840107f228daa62ca4b1462293452b87d914a94f5e42394d70e0a230ca6293d6a9af1f348f254c59bae0f2c20083f915e94f5e43c83cb16ad3756953914711ae4f5c56e48c591862314b4e88871926327c6158dd5158d4c961cc85ad22113bee7538efb1dbe38541d2819326350a963718ec085274c9c14982a5264952f690b8ca4a973008439687290e5e598c2d493410c5617ec25f9536a9633cf47fa83470dbd314e55387bd18a552be1fc90e92c6552ae307833ea91b52346c854a9898243d287bc3fb07b11f3687b87cd1621528659e8c9f189a499c61554938466106272ace55077d52368c3927aa8ff1ccc58492a6a8fb0e4c16b836f058d51d6297954ea8e73d948198422a8df206498282c6a8d340cc7b2927aa8c32b6c6eb8c62a7d319ac8acd3e922b200baa2dd2cf108951663358e7491e310ac47884248d731ae49b25457a7921b1c35a4ff5a4321b743b98ff50061514616c93eb269620643c693048f7f51c42079238819b03343df543d84a210aaa1dc4c501b150ce27a8c030f7a2a0a988cab50c2e2af2823d029208d430652e8b8916c22db45c68b8521822b7a982d4250845421650493049b2759546d14d8b859a4dca349ca131f021b7436f877300e210aa348c6931b161a446c9500985863d7406c903300613d7686782c322be131c06c4e03a0f244540728e029da7093c06c4ec1802e1b62709c4c70dad36a61a182f09b47365c32780170ce23d726cbc4e90db136463c5842a9a5b014c96846418c8242124a5ced31d82384c87f8da287630ec4213432b9b22365c6c18d2d1ab236a419580df074a4022349c6932e8924e64a58938a28f4c4482b44819f5a12048a394709613236443c88db0ade2c243cc54258192034c131541f8e820db46f44fb38e6e3eca1d8c395076206c29f5c2d9103210927e5c42b1f9610922ebcdaf1b5235bc2eb8c889f7f324c30b8c9e84c31e3413040a59ffa3efc052466d8e820db48f4866d27d54c8e8c38419264610aa337c72d089119b6396866d0cde4c12a07cfa129b1502e55a8c8f047a2caaa00cac302c6309a819c0d72065435611990d5034d4feeabd870893e73cbc4f953f99eca4fc608085429e9b0e4c1ca80511e994fae2b88730a02f405c1cc53e58d7a19647ee53e3838a00ba600c61118d50f661ec905697ef1d2482b4bf19802415a5f7cbf117ee56d45f753df973256d45cb52e1880e4f2a8cdc1cd07e9257e33d87150ad91ff64af87fc9fdf14bc2d191b9126e1c2459b832904263fba402d263265e048440242a7854e466c1c9846108e628222cec2930b394ace3758a0309e505b6153846f02d94a4e25f85f0a29b19f438a87a0953b0b741ee4467958214bc54e4297a29a119c14b4c3998a614bc63c4c2f985e14bc61c5271829a04ec71b50a9a5fe289c0814f97817a0a743749271063134de69b916696af2d5c9318b5a8f2330246068fb7180d0ce609d8f54856b0ce416341858306061408b963882db4a4c3c882b50e5a05b2272c36d09c93ab62fa92b29d1f1ce4ae146a78e4a1a9a1d9c729076539963a78e8e8c5f0ff431742678a3e099a4f8c46513e1398e1fc92e080cb08ac0324e1f8bf2398a333c78b22fd119633384649beb01fc6fa48478e6642a21d8c3b11d5915562aa8e1e8ffb1ce47cb431d863a1b620b4c09902d1017602e87fc8e1717e442343d98e160f62430c36b1cc911162ac8860836f042c0db4267888a099a9eec6e52e590a5e14b9326a02f014c8844b0996120fec80b4b0996120fe456953db963a5a4c0c153d98dd6026c9ee53c988921c9c35b53c585860d4c16953bf896a12b2779c07b04b92cee2ac8ef282a305444fe8398845f0dac3b082c5077e0f0c1178b3aa777195c39695990cf92576504895c85fb1cbc2ab855505f94ee612a8088a7630a741ac82daa75f0fdc1e68a4ca72f09743039396900b112c4024b69966a10045c54adb95b62c342008b6895b70fe41fd8adaa75b29641fc8a8ca74f0f3453a51318e9244c2985c6c10d864c2a12ec25504b94e6e336848f08ba157cb5f5231818e48c29cbc2552a1a06c405491f31f821dd4a9b495d92ba00a417e53938466461a9c8c2a1072647be396836f06e22764ab74315862a47ba85ac185162642d2272c4e523d148ae14f922aa71b0d6414c927e96871b04b69449d85461272571cb4315960fe4571536d8ab24db216ac0bd053a4fe4475835922aa0b529c5c12f0f954e060909190a6130f24984537b95e210045a85313a6262d029bcc34b00612c7e58f89f7164d4db624a875f2e7216a42dd964aa6d71c9cae8898ca6d304543618c0aa6cf11a427e53618b8e054c017845f1f19383e24a8e0ea6bf32149195353a6ca46140df82ed01b14d360e5934d0bde1cbcb2d534d839617c29a5d77105b14d261bc82c698031c443a587472a663004a488c28a6231d1c988457d8afa183c9f24b6b87fa0fe45d846bf822a309435f8c22961f3c84a6e4add961e2b741fd8b6a961f10041fc8b0ea1030dec8405345a0fa08ac0ae8394a673053c8a68395266311c422f8a0896ab2d541fc83f716812d565aa83fd17294ca642f85592bea5312993c3930732052c50452d5a5aa2ec41fc8b4ea64b28240318394a567094495953238192098a98dd2b514e94c5e2289298a62b1c5433f4b438802))) (q (q (ReplayFast.packedGroup 6 0x43c1ab835d060e124406c8623092a0a3c14f9085054216e4423834b07220a6414087410b2e16346f4922f1e9240267b490091baa2e4442e8b3ca0131af43618b3f10ba2e4a7a4c06d05420a644238f1b15b651846eb8ca50a5e479278dc299277622bc199462388264d922c6c8470502163431194a11bab1b046ea46238d7a1b0c59f8c2d1942499c627458d908e163432b8333115e19f456d8dd729410cce46f883f254e1f32183c06d088627f4089828f053e421416782a1060e174c3c58333067a189421390d5135a242c8fe433380da0a3c14f8443210a0c1c2e989fd021e044c14c82a11b9a40a4164835d059e188c9b284050836104c5098333099217ca199c8310e864a0c09083330f760cfc6428a4514b72ac449d8aa6948b1cd435e8a5b20322912642cabf0d7a2b023ddc7bb0afa1af464247bb8afa1af491943338f7603ec49c95971d563bf47938ec31e3a0ccc34e90f08f7712b49608939099e565c7558db71d86385c3d88ee28c4701b4147829f0886421418385d310621c9494182a1059e486ca34864f0c4612b48ff92c08c47193c90d94c4860f01b422189fd021e044c14c82a11b9a0a3c14f908505920d741ab8121050216e44238447060e1c943a185930c46112c960922f0f764d943718405142612f436b86ed19b240d42d088f910f222942b7840116453bbe9aa8939158d336677d8fc88f770a043dd462380da0d5c16482990542110c4fe8dcd0226111c147829f210a211c087902906ba0b3c1a58391050212b42958eef0c460fd49b282dd080a106c2098a0319b240d478d8f69056e01d46228b329e3724e44a58ac7153e11445554cd999b2312a311d21b0c453bbe0879739245e13242a146239d821b8c7a485430a361b7a183c06d06ae0b2414c82a1088627f46e68113088e0a3c14f90850b72043c1ae834b07220a042d4860b2186188c1fa93652cb60b7420280d90c423bbc81a830708022cfc98c8b3c860f0c1c80988089ddf485c66cc6c10d8631fc651956b1939188e82d835d06ae0b3c1a581210502486c31186db0ee61afe9c984268c47182c42384af0a3e036431187bb089612b429586bf0f9a41ec63e91c119351afe62588c520f64c2c35f4c4ba54e2e1e8e388de8f77211c3dd8b870f9a1f2cb7e94a0970f23143e5930b26d123165a183fb18951eeea3f87cd0f963d6c64044478ebe1ad42d4852721e5110e036829f005605542d685c505fa1d041c88443088d1b1e33887308887123c2219608888f00ac0aa845f05920d7416784ad02961d94223867108911a4e4628706829700ac79686b52792146c260854280db1b1c3a0839907261ca4396836f224a052c022807910623d7c03682d30d264ce437293b5063207e479584232012434411990550ba51a4e169874107320e4c394872d06de44940a5804500ee1cbc7af8fcb221251bc3b99331091e0c6496f844880db1b1c3a0839907261ca4396836f224a052c02280790e5e3d7c03687bb05a61a4c2fd8b87058e206406980d7084618b489f85ec970f1cbc161848f2e9a4e6c91880d901fe149cb0046939ebe1b1c1698f3d00da0e4c892814b00ee0dbc1b88693058e20641a380311b2d1a4e7af82d30e820e641c987290e5a0dbc892804500f20dc4247900925a6093421584230eea592434982050982010a3ddc3930e52449403686c70e820e64396836f0296011403b80791ebe12341698f3d0f760b1c40c834700621b623ddc72d0e521cbca6e974c80db0e4c39488310d8e1d041cc872d06de44940a5804500ee47bc3978f5f0f3a4424992933127b6129422482d31e7a51bcba684cb0dda189403681450f9a43043dd8b7f046e502c21195df280231a42028cbb20621c0467b4b7fabbe31a406088f911fe5a744518637194905163a287330d862b6c45288f90f061e04642814480db01b486087450ed6235c7978f3116fa2dfca758b868d8f1b1c99c839302961d041cc87290e5a0dbc02293271ebe0d5c1ac807700f220c42e9836f05e20dc4396872f091a53cc25484488d8f0e4c3948831224a052c03b932527b60e64884933106b21e743a0872d06de01149938f5f06ae0bc4166834b23de1cbc25584a5089212bc76084cb09821dcc363862519b23bec3e695df18d2535c2028427046e4f5c68f8f1b1dde19e4a5054d798e240c447c87350e1a22342ec8c9e9df71b043618dd5958a0f2c6144cd999b208dc8a387cd118a535a66cc427080a37543e688c51df65c84a6b81932bbe31a466c9030a64f123c6c5414b82960b6a80bcca7189e2e4c1fc927282970e4c892836f07323d7c1ab835905e2405c99c932702965384a3e54f3888a3b0426384c10ee61dec06c80a9049a591c10254e186b20d7439488310e5a1cbc247974d0ba65376867824d29c216a44d9822d29b95386b2590d129bb109c3b987750dba081426080a8a9af1c149ebcc690dde32a48008ca6a28f4a9c8a388df15ba1e7c3778704a02f0e4c3948831202d4156394872f20a9405e80b93d70ba553168ff9234a7af44941ab947d07260dbc1b8872d0e5e0544998848f095a5d34224851b098248d280bd12506ae51f47af839306b20d2c8f7872d073204842d68495202e211ca2684ad0dda1bd429592350e164f5ca6287cd114a230c38354c58e0e1b0c4618adb11494f5e9eb8847298a) (ReplayFast.packedGroup 6 0x1e436684ad083e14ac361862526be0cfcb4f8abe81df3f2c3b980ef0d6a3cf46cb40ef8dda051202dc13d00da0a3c0a8848f05fa117c14f8f2d08924a0c346832b27b60c1c1c882990e8215d402d80ef05ee104c10e84cb03a1087621683f50d9a1b4c26384cb083e069c5098c6901b63c447558f1d1d863c9c10e807f21590bde21180e1067a169a077c3910e821f34398874301de108c202934521aa24c46348d1b206103be89f8ffd067a5094498921918d20be4860405b8aea04f4036828f02a2123c17e845f053e3cb4224868d085a0cac9ed83070722048414c8741098e132c2608625212a016c07084130822284c367934701b601e436686d3083e24e4acb894b1e4e36dc7f48f1c81c31ae4211405ba12a18943468fcb03aa1dcc02d80e11f0247e46cb40e18846393478a8f0b1d16384478c942500be143c24480e12432407c1918f0480b707543a2876b11c21f4446f879f212a189434684050846393411b94252432377c6cb86ed0c660b6402d880300d2565c0ce87030e0a0e8c28280ef064e20547b78dd705ee3bc2195c32b00da0a7c18385ad02aa043c9b2840507220fd41a082dd0c460a648ad828f05420a042dc884728a201e43ce84ab01b2098c21592950b1a3bec26848cd8992454a2c6c8470502134409082810b1a110a223c847088e1e4659f8ac919063284200824488874a9c46c88d7115621e479787450885134681a84d1088f4f2c98c84468b1b1d1495388d911c222ac451858c8d4f1004185458d82420a0490b9057281a182cb648775085608dc2c687a10e2a19f463091b919451636590840116f1134663282b7167d111eba48b3c8887503422187a124c61c5433e8c9c88871e4463d968d18e90cae1838fcb0f1601b4150828f0eea16b442383911e9a0a7c0aa877328e61eac14c82810e820cac22196c90c16164c968844728a201e41318423080a13442c687cd2026233a2c6c8c5069e3752268c2a1108e0a6478d8adb288640c2223c06d051e0a7c3a0839127d1110e3d594731f961dcc3ba8155065600ac315844300f21e7425584a50952098c27e85a9084613343af90e51f021b6a221d45105b21a9c8ac432b8056034c0638fcf20be4864195933d0ebe12542d490c30466108a195c2d90956129425484fd088e133437c86da860f01b41c8828f05420a7c14082cf06ae0d741648307267204e44dc844309d223740bf80d909a2122c2c7806d053e0c5424584c709fe4ce4167839102420a843a085d30ece1e2c94188310e4e06ec2248f57094e14a4195858d0d923a448eb84050f760cfc64283d30d7a296a2c6c12107ea46140d981f3080a1eec19f8c8507a61af455895ad15710f4e559893b15510cae03681d905920b3c1c8874106fe0cac3648e9112720f4cacb882d1d5636dc77187ed1bc10cae1fa8e0b03e624e419583d32b2e493470144d191ba0364263813909d21d0424687ab119a13443988449089616e409c88dd02fe0d2c3a08593094e14a437689fd0d923a445228efb0b1a1af45638ca52956327a522d213254e3bba4fec12107ea46140f9840519b23bbc2c685a111f221e42b786bd190123760df86228be7157c2fd81c1252648c2221c44300da0c1c4dc933906ba0d5c2e988310e4e17cc2fd88dd291a036489f84c50be123761269623046649ea2f9c06d060e4ce422185d310621d0c150813924364a0c9ed82c902423d5c46e85f3230e1eec50f89fd0d7a30546058fe5184527f660b8c251fca30322f9c06d2672174c14f8299051e0d5c941835d035217cc6d148dd80da0c1c99c84430ba620c47ab87250e4e4a0c9ed921b137204e4164835d06ae0b3c090828f05420a6414f828113fa036424588dc93fb20c47ab824d24f624e411595971d563bf4761908f1e1123761a581a91b4617cc8c380d903ae131c22486df08961bb4401870526aa230c43c856f180231e2401cf191d563bf476188031e1117ce126927b04564a8a221c06d060e26e41ae83570886134642f943b1459110e036829f05320a841478357060e04e490d82c9137223343d5848d0b724ce41ae82cf07221d0422188dd01aa40cc0eb858f062a10842138237108e13a426887310dda1d0c4fe8a450d7a17ca522cca1194e183c80b49fd8d861b0464e868919452376466864f09a11ec66509263190516366508ac92956329a268c4e909a1110e03682c9060e26e4466829f051e1eac24685b9243604e41ae8357059e0e44150829905021d0422180d503ae163c274858d0e6110863ba8421040916363a187250696368ca7984d10b1a4a8c22486ed254e08dc22593550be732943448c9e8b1f117450184ac8b1b237c3cf834b09a21bb4382444380da16e416488cd091a486c1ae8357059e0d2c14c829f0e820364327824d088624e42c685a90e4a13422c6c48d0c16164c21e84ad0a562e1c95393fb15851346a7986de888719c42c7430780da0d741ab82cf02420a3c1508299053e40a422189fd210a3734089810f060e16347a493650c46101420d8a1311ba147424985230be6174c418849f0e8613d426887bb067e32145228ab11276314a268c9392b2e252c7918eab1b6e3b0c70b8ee31e4a13443d84f498b1a0c1c2218f49250651a424d4f4980da1634221828f053e42142e94597892619ac906458d860e1644036844313fa)) (q (ReplayFast.packedGroup 6 0x4dcc37b819f05920b2c20c8ff5018e10e4a8842f780b603bc1ca872910620bdc195d3390ba50bde02d91e900da0a3c14c82f705e203bc1ca872910620a7c504872d0e5e174c2aa93310af21dec3ba9059084e0d741678f650a8612b421f86dc81df016c1ca837100da0a647d6829f14121ca439791e9051e1234077832b20660bf41dc918702fe0be4a5c43b98e521cbc119900a865701b41478299053e016c7d6839523d228241b880ef0e521234396832b0e5a0ee406980d706ae05fc01894b9144e21121dcc2f1033e3b043b9877b0062109ca9b835d049a11140eb432b891a0382077c729091a1cb439780ef1f0240cc17e937321ca40cc8128d9726ba1dcc805932285fb42741a294930b5103be17b848d01c203ba17bc357260903be1788ec10ee600c4213835d1eca430c85b85a881c31adc96982c905963cf4a588423033e10e49f884ac80b703840a7805b25da03bc2e94151a42e50342be413d8e9a30fa077c06d051e0a7c02d80e102720e4427487411ec5038602d92ed01de120407085d281df03bc02d840f027a01b414f828f0b5a15d43df82c905ed03be09e805b01c208bc036829f05320a3c2bb82fd01de1c940a843238bca067e260911a82a3054420a8f8105490546223819f0302108c21380d324361dcc6d140ef80b603840368391053e0a640a88417082a06041e182cb22c603bc21f858e85fb17142b88575027a016c070822f00da0a7c1508299051e0a0405683230e4a1d0c2218405082e10547c093450772051431282fd022a3da463487cd206a40c439a8cc301162cf217ec625080a0a0417e832b046e3d94872845918d21f3481893d71a3d11663b588d91156415c56d939915b90cae195842a85fb0b3c20d82fc88871c942218447877a0b2479e82c100623b02221c725033e0604211842701a6486c195c7731d810c8e036829f07221d0427b42fd8c4a24e4acb81679c2e36dc77190ff1d85054672a819f0781038603682a100b61d8c1c885ad1e9a0f0c162886107820a6414088310aba372c202884701c21c2c17e815115b6375c0b340e180b616b4430855d00da1d8c1c88f4d07860b241e082cb05320a0414782a1053e20c416280e11b9608dc4238121065604547b487cd2b360c8a195c06d05420a64423844306561f340a8959b28c1110e03682a106460cae150884705420a646eb8adb02a34eec45788df107e1f34a318adc81c3105c430802b0c320bc42ae842b0ee61dd46e58657080a00ac30c855d021e0484070870b14060bf40a8832b21f218ac28f86da8657477c24890e5060f3c4479286ff1e4d0bf608a8167888e40d20a8c93902a2183c5448a3f157a43dc55141519586503456040e1805618642ae8847217a03843058591095a14ac0a881150f9a41ec19141519272054431a889d114222ac3cf867d0e061bbc5624151908e01d455294bd15324c5c52b40e1a3be16d4323849124a9016e0368391053e0a3c02d80e102ce05446f281ba82cf03840368299051e016c0318167060e0e4414f874102a217ec2f98de5028a44fc2118d9121aa1d94a3d9600843b19c436f41dd8ce20caa0a8c0e100b6053c036828f00c6059c183812105420a042e9878b106236449f584250e4e1c943a18237095212942028449095e05440ee935f1351077663c8c9726be47020a8c15113524c642be4151a632326463d857d23810386036828f00b6018c14f87ab03ba038426595ec81c3016c0ee806d060e0e44147806302ce23540708671091a0be4b3184c702a2284a0eec05b043a01b42fd813907220a7c147874103ba164c2d3421d80da0a7c14c828f00b6018c0a7813902ce0c1c1c8812105420a043a085b9043a110c7c0903321ca19c436c86df0ee63eec17e44438b721eac0908031084608dc27b872505020bf4195c6d70dba0d0c7fa42fd895e1304191832b23722274455887905f90cae62e91c318ad0c8e63e8c5f194a4f9465342fd8f624e6464f926319010be625482d8843b01b414f828f0f56016c09c84e91372059c99c830702420a8414c8281043a101477d8442843b108c11b848d024208742548e6f29620b6210ec281089212bc2608efb254e2fc446c88e1115621e4451821d05f20f2c2338a0727590be631e83cb15162afc8d08a56843b2d5c10e83f90c7a2fd210ecb5707f230bc5fa91c317e5059e036805b26720e44147829f0e824a0c9f485d282a301e416c4145ac7617b2077c1671406411c27a405b8656016c077806d07220c1c14f8155021e174c036828f0f1636442128fcb27d63d943db83f481df016c19592830ba5016e195805b0b8a1d9409e806d051e054417e83910e821b1a02dc13d00da0a3c0a8845f05fa0cac9ed830705420a6414f868d25063cb424784490aea016c077866d05ee1d0c2658413080a04f4036828f02a2117c1c887410c4a31a436784c707ea284c3668079083e12b419f852b2d3e2b0a077c45f089204f41c887411f961dcc398874301de0514211934521aa24c20a2d13f067a24c2077cc690c4a1f3425784c1212a03bc211840520621cd43868cc31a0633f46528c9f08b254f2077c7cd046e50945bf92190dda365a02dc06d027a0a3c0a8805b0aea123c17e845f053e3cb4224832b27b60c1c1c882a105321d043a284c7099603bc17b84050826104450986cf268e) (ReplayFast.packedGroup 6 0xd1c16c40e18e5219c41dc80e082ab03bc150805b0b8e4e441ca87291062211c39783990502420c915895d0ce200ac03d834b06ae0d74164921b0296067c3b9877b076208dc12781a51b4e106c0a280d90c4a122c26392d3043a1bb40aa87cd18d2287c9398c2682ab211c3a28459168623147b4885d107e1e7c80a870681df016c915895d2722171c3a0815505320e4415080ef03aa06ac21541d58ce201ec164921b0296067c3bd85d1024200ac01694d121aa40cc2d38f9903aa1d94ac2917283ab211c338848f0d6e1ad4a2b87430dda112c58484470ed61b0c56d88cf0f963cbc90340ef82aa0a841c8829900b648ac4ae8671005600b403d87410ee61e2c0a581dd099651ec26381d50c4a1d9407782d91f021aac36c414b8ce20d74164921b053e1b742478439029612b2150c5bb00b50a7e015802d06ae486c6d1415580b64e3402d922b12ba0e4c0aa807b05b616ec338802d2caa067c397812129a2101486a934520663e64508805b0b8e4e441c987291062211c14f87cd18d211ea14fc05b0b8e4e4403d82db06ae0e4c3948831245625743a2947d108e123c35884ad0dda112c584876b0d862b6c46787cb1e5e31e47448c6a82ab0e4c394872f00b648ac4ae867100561d043b990e70996131c0ea85bb0c4a0554077422f85e23b02077c1ab034203ba0aac41d24fd03be21182352145016e0aa908300b60e6414f87411f5a47a41ca80ef0e5220c48e985bf0b664f6c50483710e5e487411782a109964bc2150c2810f1a075419582a1080a40d42218505249e34c2150c2810f1a109415082c9059e119c24584c706de2a0c9888a1e86df10941a5884720120dbc616802518550cae3a282811df61162150c2610f1a1094213835704a20362117c72d0e5209843c6848f0d624dcc86782c92879055602d82610f1a1d04195828f0532055411781390fc2406c12c8063081e105c20a82cf01b214e424592ad095a163c30e95f70fea5924b6a422f82aa016c11785bf090108be19582a10532016c0aa92ed07220a04130878d0b7e16cc43088471e9a08bc0878333080a105c20a80d91fe212243e684912069122608a874508b10cce21282f785920ef20aac32b051e016c0aa806320360d5c12c87e1053e09843c68741243a03bcafb831511ba284cb6a8539098e0fac956858b0439055602d832b0b7e0e4414f82610f1a055408782f7059e1094215822506660fd42088a130a721294322864d23ba1b3436485288667122402d878d06560bdc167842508560a642df82a10b96101414f81550226043c1408333206a14163e688470c8a19342f68491abb61e42199c48906560a8402d828f0b7e0bdc2e58847053e055401587410b661d940228efb0665122602d878d06560bdc16784250856098481980710596129435a447babbe40c217bc32b053e016c14785bf02aa043c14c878d208e0e447a682a10502098417b83f107ea188c90e82ed14260b7429c90bd0b9612b4423851d0926514420d849108f6291c52e82b7153d11ee19582a100b60a3c2df83911e9a0a643c6904705ee487414f8155021e0fd417686230a7242f42e5826107e2284c256851d0926514420d849105021d0423d85250dae16cc42382dd02421d1477d8488892324e43de8f6889131dac46c88ab10f24eec58f8a9b056e296223dc6cb0b661d9408842f786560a7c02d828f0b7e055408782990f1a0e4417b842508563e041129347068a0b62199c74505420a6482b8f1b15b50bde19582c906ae0a7c02d85bf02aa044c08782a105320984199846708f617b417b447b8b6600ac3c6864b0bfe193485e8427095a40cc24d44678f1a191435f42f78b66172c3c6904702aa0d2c01583911e9a0a0409084670836094432880d9091211ec256851d09ea50cc50f93110f7a3da417b44898b960554015848908f7487423d4489908e12b428e84f52012451a233c5b30b96211c140878d084e1954202852b0a76122423384428913211c8048c4a88cf402449c433386560a7c02d85bf02aa119c20290330836461c11983330bea5b22199c05b24360b241ab834b00560a8414c878d066619543bd85ff099a4952199c5b30b9614ac9d986ed0665119e164835704c21e34213825101b2124c37a86b4888f1f343e58c6f164631dc4ed8c3c86df287c2eb8195142e3a2a195c05b0e820e4c8928f5f0e521cb42df80ef25a201dc16d8359224a016c7af874107261cb41b785bf0e5203bc968807706ae16ccb2a834b004234b4195840520fa461c119947d224a1d0402d8f5f072603bc8f7872910621e3416b844709421ab47568596888f1cbc256974d0a56192c37685ed0665110e3e68a4726222af45418aab1ea22a42199c3330f9a1a4a199c74512b10cae892805b1ebe1d041c9872d0b7e1ca407792d100ee0d5c69682610f1a109c328825101b212b4249947c85ef451c42387cd066623a43cf887f0e0a1bbc3d840ef84c2406c1ac878d0fc2406c12c86012bee461c1158233040a4a8c277865480db2e145c68b610eae32ea02dc05b072a1ca441880ef06560bdc02d91e91f5a40cc0368299072a0a7c504828f1f020ee4872872d088610fc36f444380b60e5417b91e91f5a40cc0368299053e28241478f81077243941b8872d033e365c36f877308723f2c7cc9586877340cc396848f2e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c0624d1f8dc2347a14fc73f053d34a62bd95de84cf1cac133419f8ce2067a62cc74f1e3d26163a78c589217016c86e450b8e6a261210cc2190a1505a630381688f8f242c3e34d25842a404268fc0d7213532ee3a78cba9a37032c79d427583b209d267ecdb900c90c4607a831099b31ef403a4c97844224c2642ca3307f6298263dc8d911be3494632cae52d1e2e9a630c6ed0b45314e16e938298972d14ada8b46987f0214b3c4c3788963e32618c6e526761694b45809d1802284c84b872d09d2070c81742b58c0241fc15a449185d24f740278491003a00848c88c2f0e5a51048174c2f8322425c26647fd91561ff2586c3ff07ee2c3251bc3ff07ee28da614c4af26d92da639f8b6898030ba449483f32d4614846944bf3880a47aa5f8c6ed2d452e1e257917c96ff1b944ed4b798ab255625bbc23d03e12da637285c096874cec5d84b1f9226243c58acfef14d52c265e0845117992bd654d8b1529b2316a571c01b02891ff622887fc95bb5cdca3d415f82be1ad248ec6ed12392b6e12a842a95b31cac93896c695a706b46eb425184a2514a567c5530c0a08142f880e312612a2691b8a88959b096430092a0835b2b8c73183ff159d059e0d68166951309648244a5b8e661d149284a45881e0bbc80183bc946308c44984a27881e46dc1778e3e942f0934a294a1184a23f9a504c3591f2d27f639e86e12bed278623984611a4d276e42f968b0bf623342228d8f05ca0c624dccb4507f22e9a134c269169925765a5840115d5252e7728ae891bb2b9cb478ba891ab0ffc1fb8af4918b0ffc1fe8acc84270ca40758213102921863de8aec9007200c1ff83fd15a5200e5a3840115cd0f6609783d88fa31ec457247cd8f9a0ffc1fe8a308f9b29242008a328f7f2b641fe8aec8f7b10041ff8b4c8f770f245d747b188020ffc5a24791a47e5354b2a84228e93130c31385f90322211429380d513010c76174831c809f4f7402785a48e8f1d7c711470b8986189c42281a10a363f6a367c097013a433c22c46cb8f1a4972363cc5701162dea35fc52b20f51aee4c991d505e2035c96746b9818e55e235ac74913c11ace50184fc8d2712448f6466f809a4a7a268c4bd01b112fe25f84d08b3b1ecca9b4397829e0e5c238845f0b3a00ba18ac04d062919b632386ba8c9b0b74325c4af21e9190e61b8965186118ce47088a32371188e39586d68c33186460c8753185918663aa87571929182623787fa829305248dc45f398fa114462f45e58ebe125499445d78a7e3d4a2dac6071bca12fc75f96012c0a07dc87792688b2f56a43cc45918e9e1d34648458f8e6a42fa2c6c22f01ae516a294c2bd058208ba287cc9313ee3202282c8e9107e21fc457867f0e2a19642b68c8289cb11c48c844d188ba453a248d3dd00961692244c45d005d120691c83f088f7101492841559bca0552233c3291fc10c8e2748323005d11662749123005d111e3a487471921110e32c86a0887f149c422443da19e1aca1dcc52b1ef90ec63608c28873319acaa243938ab25c721c8d2630ade114462e436fa576130c422436b8c160cae376914085ef022c8cc42b58c860362150c66b23fe3cf4359423583ee08d214fc603218d07260e4811e8533007c0a5428f895a48d416d421da1de49920eec6ef159107560e385fb0abe132c2f841af8e5e19ba0d5c83f0f96490c45792a4834b19c41914035806a422a0d0c0c901961be20b3c043035e08220aac4cb0891054621f848b1089052e16d82b505ad0506371911b1b521b5a09acac926322b1a082c65901c103be65386111929038639a943e80db00ac2fb84cb0f91016e02d85cd00b603847af91e900da103c0d581a105ee108a036c0e123d204847af828100b61394ab885cf236a171c915807b031216ec0d585d101de10ac21187730eea101420984112696211c015802d091e163c16c80ad1eba488408285a70a56074409a8c6900da577c818969f080201d209ac745026a1dac46c88ab02ce319c8a6935e826b0504818969f0d862da2077c05b0ba2171c0709571108e47a40d085bb1ebe0a042728671005600b42e791b506da48ac03d874106ae0d7416480ef0ee61b8ca6884050826284c24581350eca507c21e873103a212b42a283f50a560b7426888470e8a05447b48b430f760adc638969f11f6559c5bb4135a19e1ad2077c34b0ce200b41b6874101de04d42098a13221a122c263858f0dae182437a8765283d04d6338802b005a0db43a083f1026a1d94a0f947b03a20354422413586da0fc40d98671091e1adc35a87430dda1b4c86793c90396596c225813518d2287c6079589184104d68f48121026a050450f93032c564da20a0c6c326bd04d6909876a81df0fbc76086d90dea284a070c05b01c23eb409a9125051e48ac017805b01c23eb40d59125051e46c4ade867101de10ac21187731f02105476040ef8ce20384ade8fad00b6068415092ed0b8e511c4238121224a0a041b58faf236248ac03d835706ba0b240a583bd078605cc6cf877b268a1d0c0a280d90916131c224844b088e045422c40e180b648ac03d80e12c1e05042dd939681c303bc02d83950732420c915895d005a01ec0aa80e10ee600c47c083b927d503860aa80ef00b60e541cc90832456257403d80e11e7a0b62070c1dd087e19c436c80e1002e) (q (ReplayFast.packedGroup 6 0x539c5ce49c58e7e180c3c690c6930326046de8d23069e1b8c02d92a711b2235c4468f2f1ba6375c4ae8cd91006152456b872d1389374e371835905d24cec0cf91f7053644dc6e984bd080a47e436d4dbd9a460d3c02d8ba71bae17346d14d23930236f41a786e300b64a9c64688d911ae22ac4468f2f1a460f241e58dd71d3e321496b82810cfa195c38a8ad7282d3a2e0da924a9b7b016c1a780711919274e097838e80e31e342ff86e306b245ec8bf826108561c7c819807113a647fa646d2a711b22d9e0d6969c93032604630834e93030d3c4c0805b172a23763e385f909864d343718745254e415c46c88e119b2200c8f088a311ba112c313870b16ce3df2636c05b0e8a4a9c82b88d9118a2b849408b40972b17e4261934d0dc61b2c5d382610e3e1c2c867862693030d3c6368e8b07920f2c5ca83590986016c2fc874506d6415c2028e9f190a108c6de8237191a2602745c05b1a4723546eb4c6d80b62b4a1b5cfc906d6485a630c5bf132d315639a82831e7130ce1778dd2985f19ac37185f90f8e2c5c2618e1f1eda001c0ba82e7005e34b48678a0318d92e9e37585ff22f61c8c38f8956972b17fc375917b0e3e1e3479a84c30f922cb470d87490c4e05d40148d2d22ea31548674b678a7a433a592d3b728612c5e050846d253d2b96376800695af5b3c48e92908f8f130c0c889290e561f1a4aec95d07fe25741fe8ad692af0ba48c5909723ee284a46ac8d512ad265e26186e30aa616b42348e09165a08b493c48dd8e5619c433990710f8e11b471f434f8cea0d3a3d8c611126d0d3e02d834e86db2c5cb478c3283a30db4174902f185e526401581d0869f1ec446e83c908620a0457b83ff069d1ec636188dd132e2e5c1e58a6300f62e5c3a58ae508620a041a7876b0f620fec46c86e5051a0d645d388ab05b20ba447a90890d02481494280f725dd265e6918bc091bb1b0c7458431050223741ff825a91bb3a2c5b38c610802348c46e8ebf0cd610041fd8745254e236446f88d711c221ac3cf8f2f11462e541e585ad1dca460449b91b90b463ec459286110c2a1bcc4cb8fe09dcb171c5354ebf97460f2c2e38a6e9a4710c4140937491bb312c218828126ea36e43a28d57254e23745e488df11ea14bc6914db9ab6a2f325b3cc6116ce2da42e18da296cf10c45b386e50f1a09841ac917f28ce10ac94290891b712d9e2e68b6698c310c4140825a972b2e545cf8b4118c24652745c6c31d160f241e68a350b8e0f24ada8af89d172b841e58a330b8e1d146ab8ae69b9712bc9484c7b895e0b7436e4c65870603825a1cf4b254d2cd6228856c961b1bb4b794b078cd63942568c60b29ed29ce02d949494870f3454d4957972a0fec570494f879229ca4a2d4e32a3918ce1e493a6876304541d84431886204549b8863300b6171c8074943966a0ffc5f144318862016c9b88dd7220a0d64319894315de0fec5a1494389222c32233cb4f079a2962218c6c312ae18cc6e5843107ee0ffc1fe80751286119c2488b0688cf0ffc1fe894307ee0d6495388e11146235c79788df0f3e236443587452676460459291b91f62168c4a7886308cd250e95388e11146235c79788df0f3e1d144a1894515a22c947f791b91f62168c1208863298d10c695388d912ae18cc02d873308621f442488c6488634a9c47088a311ae3cbc46f879f11b221ac3a289570c66016c6e5873314860bcc1ac933b1d7a3a7c63d8085237224dc7d8852f164a1bcc8be84e101d6183c1a88431096e219440b4a43a54e2384451805b19b224dc30885ad1ba9255e3618dd68ffb0a0c12d46339b964dc431987fd12ae3a4402d91051d16290a748c359020d3a2e08a83c9184644c46d3c5bb1829290e02d8be3226228e62dd8bd492af1ff4319805b26e2375c96b91048ffb1b0c3fe4953858a382a3feca391b9618cc0c4805b14860d646eb83f707fe01d495387fd26762c1a3fec8e11146237c3cf88d90ffa255c4a98fee9487375c1ff83fd100625945684a398d861d1402d8dd711ba51ac6d34633a6e23a2c08a86331472375c1ff8a42947318cc74883ff079a28e44b28a3a8c673a2c08a805b1b964dc475f8be314da2efc577823d0c664a9a75fce8b1d223ab602d8da7022a1d14b8788dc9d233844745ce8b00b64dc4a4a83c9079a36444b28a749d17016c9b8900f00b6375c6d1835926e252543a2933b11bb1ccc3b588d911ba52246324dcb8b9a372a705c07b05ad372e6e58115224a1e349b88e0b06b245fcb5b8405081e16cc74583cd1d1628de51b8dd69d173a2ca068be89d172da44a5c7331bae252c95388d910f22374a278c649cc70f3472ac7cd1bad388e3e68e109b4f369c4014e0ba6e2372c08a91251c1644146eb40ab800609840554e0b9b9644942df8e2310061f344b28e0a9c47372c708c1151bad382e1e687d09c070b1482096032f31011602280492321041e16d9155020d372e02d8dcb26e217348074dcb9b96170c6eb8dcb00b62da46d14dd5969210045744dcb8b9a4dc43c68b6706b21b946e54b6780b62d9a6e6cb0d2739372e8bf826108564cec18c8db9a066274a6d3c9650fa1368e3e683cb079a4c4a6c8d03714ed2d9e3a294951bae1f3440183cb079a355c5cb4a11805600844f444298f1a2844214426996ce09a2036c55300d934b600e92ea818b) (ReplayFast.packedGroup 6 0x19acaa28bb88bc310640c483c90bc222d44b28c08916b0d3c0ec95b50e8a26dc319cebf0ed517861e48bfb037a0e246eb441980a60d3c11ac25501a106f63a292a720ae1e8446c83870e2a277a068c607014608141ac8f0b13fd014e11a85bf00a603440de83cd07924ef4525423580a60344109c213128a0d3c0ec92a711be23843cf88a3083208d458f8937079618442d68b9a88330f341e48633123224547f7423594c60f2c5cb4213837a0f3431995b51b2106f69ef83cb1b2256d453140d18b9a0d3c029814301a106be3cc94bf01c103462dd805301a20d3c12a87450ed606f4211842706960d743b987751de6134409f84e9015230cc10281bf035e428c3768e12837b014c068834f04aa101420981bd0bf64ba40e3813f15c506f63a2876b11ae3cbc46c87851bae41cc1c48b5681a34a9c46c8dd30792084a029c053138a10644a2874500a60d3c303876b11c2228c0de8237049a095c26d82351bba40fc06842359a460f24a8f41bd88321d143b588df0f3e014c1a78f2d037a318411a8405084630cc1a5972b267d08d64a28fc9242e503437692230c1e4cfc69189f907920f2ca2c8a6e837b014c1a784190e8a1dac46f879f11b2223437188b508460d2c1ab94030e121bb4295922d095e12f426185ad08d2428c91186251e5a1b8c30384fd046a080c2bc81b32c9606f42a28d970bc23cf450f8d22846b2c7411a48b5880a485c1b585ad244510662e38053869e014c80d834b0fc2101469992a680a70d3c303805304ae093420c8ddd120a034240bc66b1df510661a7805304aa093412b86e30e6a3a6c2bd82f108320d2633590cf2a890bc695388df0f3e22d446c88ab0e8a1964503909129d2503437786a10d3e455c80e8e2880a70d3c37180530896181c39a82f1254e2364455867b2122195c3c78419102e0d242118c6506ba06fc77d478fa54e237c3cf836b0c4e1014376878e902f4a9c46c88ab0cf61c5432b868111ae3cbc4468879069e205c1c589912cbe468456b91e116e9205e4468879069e2d5c2b6899123422d1a268c1c30266080a178c34f0c0e3d2c40b834f1de204cc2748f0500a6594c22e8c32835f237c3cf940280a70d3c3038735035e1d143b588df0f3e0bc41a48053084631941a5835d037e500c37684d086931b8c303840508263f241b5940d0dda10643358efb23fe33f47c442f1869e181c0d787450ed6237c3cf82f108460d2c1a495ab04061c242958f7d17de06f41a587450dc61dac46f879f28061bb43778d971e7a1cd420c87671c1e174a20cd30913010d261a587450dc60d3c303873502421dac46c88df0f3e500c38486ed0dde14ac7be84fd16ae56044c080290cd659548ff42f1835e0d3c30386e30cea101481982f11ea20484ad58ff71e76461c20c8771068a0d2436c872b0e4a242e48582d29ea306943a286e30e6a3f243b5836b281a1bb446c920d16ae19ac4c042f186820bc48ba95a0835f0d3c3038ef1102e06bc99b82030132070c0df84e91df63c1470595fa835f205c1a78ef10c0e1b8c09984e91e0a382c7a88c33098213ec0fb83f102a206ba7a8c34f1e9b181c208841301b202643594e0b8dc612f428d976a902f0d3c30388171e952fbe1ab86e3214642ec25e976b0a361b6a40bc34f1de21b8c09984e9102e108c1a59657254e237c3cf94030dda382c6cb498197462f7c5e6898117c9205e1a78ef1069e04cc27490331f9a205c5f78121080a16ec3a2876b11b22d5c83992169e9716ec7794f4990be4aec8514f3b9fd6109a5abc879079218bc5ab436f8dc60dba0a8c48f02a13cb60a695aa937f1b8c30381d714065c9c4df457da73215f2791c6071fee11a47914f258e7e4834395872d285e13dc09d91429e47181c79182029dcb01e47724f23acde4cd278fc35915b53c6e08796689e2b095c1268359251a0b9406c84bd0a6a040a600cc0121113c2e8ba928c9e130364501952c9e0b4cfc8ff82ef005d3bee86784d09de304fcad540538ce619c40098d271de2014c99b4ef18ce619c439686e30c0e0fbc00986d509f53bbe26195ec9dcb02641ae93d289a31b8c8ff86d705da1342482c6070986189cb6f81c7269a24126eec72b0dc6130c59681f5253e129c98f40d18dc6130c31381750282433c4f28ddd003e211406885ef258e4a525f7c6e30986189c5f790cf1089382e79e92191c1526464c88bae97df181c26181c10bdd26465d491f117590bae3718e0d2236050436b82eb0a36433c37c4817846610641a0834923fd12deaf98a1286a3101449142138e6a19d40058bee81d721aca44893723023ec42d191b91322144c109400b87ee2292000c93723723ec48c085a30c1e1854075832906a2205440b8001001621947fc84b722f93afe47088a311be1e7c46c886b23023fba00dc1c70bf6473c3da801a9ba75a7462589b9234225945d44c339866349a491c605038e248c0a69117232136f647088a311be1e7c46c886b126e3ec43058303170e38226d1cbd31792513c5de4c85ac9605fc636c37b07e131961f8837b2b050ad62a982b495132b3454481d6869f1b0c1a749818c1e1d147c78549254e3cc490b84af11b21bb41ce8f850dad23566328dea869f016c4c0834f11aa375c6e985c71b45235646a83c9079626046eb85c7190923561a787351bae31b46e988d49a47))) (q (ReplayFast.packedGroup 6 0xece1fb83890ae62d921a9cdd704d24a9c46b8f2f11b20b048d08a371ba62ecc335878e864f1d843358d3302810c1e455862f228a4bea160c3fd0ff9096e376915e823f1b8c2618f7d0a6a21143958b2d23a208b487740cfa19e47fa023c05b008d02e622e85e0808f1b94023878d22fe105c20a826101b202e43b090ca8173011c1ac901b01722da40ab82610f1a45fc20b841501b2103c6dc80cf08620b4c18f85ff1e6a386c29f84bd076a0ebc05081d320c6047c24440cf808e0d6480d80b9022a2da40ab878d22fe103c20282810582334406785b304b50b0698c87b884b717fc4a5404786b2011a073c6052b7a12a44a2404781ce5adcba58047058a096c24a83db1c1e01e4b9d89b327c1096e07380b92e962c2420b807904b506f62a8873f2c2a311c72840e786b2039a075c2e70a79039e07381bd22ce02e417981151b720b6c07586e5063e02744c684a92d8e129409d8ddd005d06f61ac80e708621bac18c80b905b606f47098e9a837b045430185ad08d212ac83186d318c2488c312830681cf0d6407380b9037a034450b80a30c0e1bac23492ff0d6612ac1a941bd8dca045417980b901d616b408a80b901ce0bcc075832700560a6c146898d0c0a285c14081bd08461054953845f11b222ac33e865705821be406c912d2be6116467e42c1891611242628d90837b285c01581810c0a1cfc12b841f077a0b0406c84ff03790c9e3028f550276190a0deca17022a00ac0c083bd059606f422f96c6837b095c35781f3159e488c3128f111e32385c6db8eab1c9a0c9c47940e786b202e40de86eb01ce055c74d806528a6108c2159725081e10543ba817b0df2036404d91f7267e3d54b0a86d5234d05ee14d92bb03a605ec7aa859b0aba3dc20bdc4b908ba4aca032c6eb05360a34a128f650df201948bf90590ee20ecc04d810109fa13e421c8e6f02f639b21d9cf65284a1d8c31490b7078239b41de848d076501967b294250dd6105c13189c323ee040407c82d9267e0ed41d78f550aba047c787806481cf16b40de80b905360a341798115131a50a401580e728a6108c20786410196036c0d092210936450491181d31dc63c9c78e8f111d861444194805f00fe083440a46418846105420294530172045430186eb08d23c246ab40e785360a344c694290056180c39f86eb284a3d9419e86f90936107c073809b06db04049b340e7822a0e6c7b990b70bda0ef491182cb1e4e3c746db8f111d863aac288832901ce065469241bd8dca02e4179811506da03ae075857b03790db62d6829b051a263405c8281022a1904a29842b0eea4a9c46c88e111b622ac4518c3702a6043c0a2922306d9190614d828d131a1902321d45d186d190619e8f65284a1cfc14081150c8603643208079254e2364455867d0d02195c22591af1089190e0638417044608844728543077a59fc2f682cb108a516c8d740b9a1f602e212dc761082a036437290ca81730d64ba880b883cb21e439a87991642079205cc5bb06b249fc2e3828100f60b641a9953b04b6190c78f825523d6028c3b89193076e0ebc94581330171190e3a281150ed6236482b8b211c51096e1ac85c704b6190c8f54db9857a409a6d1c761058a435cade8f5512a50d4e160835305b130de140828d053630dc340457d8c4a15f47764b0b81b2363c5854139827242a2623c1530aa916d6b2485b5005d2c26162876108464104b019766837b016c95388d9037a3afc8f082f1161106f645581bc864b0cc419240eb80b64a9c47088a311ae3cbc46f879f11b221e445581bd1b4603ac51b8bc0837b0f346eb83870712281c0de8aa88c87101402d81150c8650346dc8bc08c87103c20281150e8a1dac46b8f2f11b222ac39a905700160e1c321904d188d384e2bd8e9f022a375c08a82f100b6384a75fc2f117993a7e08a8735254e236446d8b210f31386e70d80d89d371d1408a876b11c2228c46b8f2f11b221e46eb8b2103ca0454b878a371d3d2c861c38b2083cb2f945eb8bcd15e218440f289f69c5304543b588d91156281cb4e8e1395e20fecb878bb2964321e44558a070cfa5a7438a83ff071215ac5904a37aabe0bc24a5c94b079a28da12dc4310502045412d970f022a3ab49d28389037937761ac86e509d23af4b458319089207e42639453139a108a6c8c4051aaf488c90b4057813a0a6c03b8471029a015a699c02906ea0af4b1e436d91561cd450387992e1e0db449b8e9e9a4700740e281332a6d2fbe37194b517de30ca632c6e309821174bb548b58c0e22d25f7c6e308c61304bb54b57a35e5daa58fc607013e4f52571c0a30c0e464c78d820493ff181c04f93a893bf433c00649cf8dc63d4c36b911b013227924e2c1c307e9260613782ac887f10fc36b4965898200ba4a2c28d0536273c7aa49158386365a482ceef0e56241245acef109a23c12029c05b00a517868a784c1052514f62fd95f50b4d1066260845d0ce255ca1c6c53d1f69014e3618052867315a42b7838d2549084e05186e306b24ed494682e501a211a48a7896b09820ce2068c0a30dc64ed43038f152cd5014e1a7805325961064109834f00a63c5406844198b8e1064029834f04aa0bcc1ac8423080a17843a2834f03b24a9c7e49217281a236446f88e10dda1bc4435879f114622d46ab8001179122d65de8bc10c22) (q (ReplayFast.packedGroup 6 0x11c0c4839b07a220b43f687350f821af439a88cf10ea1964070828105a20abc37795eb0d411f060c48c9501de151c62c944924de41ec076821104850f3e0238735190631bc5178c7c824b011c09291b705ba0f3c5f38b8d194e18be35e8105850604121e7c78f0e6a18bc1e78a2f17b10f3e32c86bd0e6a1e64070887b079d18be39a8c95172657a4077874f1e7253dc37f907a824b1cd43cc88ad024a2f9c5c696b5194d049639a812508ab2f645178bec824b1cd43cc887b0ede208c3c783cf0c82113c22a81250cee57ac31789f710363102092c7350f3222b414f867d140e049432e81e914561e4a3c7cc8318de2f3c63e8b7b0cb21af4aaf8283205619f20b9c07b058a5d2c0b9835d060d19ee12a8ef08c87473474446418e6a06aa00cc01907a118be39a94848c531bbc92c45ab8cb223521e7c28307160f3a2bec4af29fd144643f856c897340ac899448981c20e2c4f64403831a14bcaf343b98e6a20fc3cc88af10f644cc1dc43cf93ee2e121dccc83283a2fb21a9c5f703590c9e3ba842683cb117c0f243078cd60f3a178c28d1fa50b0639a8f5b24ae0e2c5f642b3a3a2189c0ba8b2d244208b44f2429f8e6a20fc4578a07035e2fb20d6c553028904c66248be706c60f7a023c05b053e04c40238115060e0b0472a83cd056615ec6eb880312ba06b41788b43290e1ee2159c115254e375c6ea895d035a0dcc15942c185820c1c14f8047022a0c9c1e68dd7035a2e547564327860e04c40238e22860f0b043c68047022a096480d87e11972534c1ab8405082e03641828a89056b14fc15a43058c3a14e49c342b5925a485a14fc2c10262011c08a829f0b560c14569429f8f1a096480d87e11972534c1ab8417056a0a7c54443058bfa1cfc3c6837322f6103c2408031218e0b2421842c180b604c402381150582398c25c92a71bae235c0d68f2f290e28dc9bd42c1808e04541608327060a2f6c9538dd704d20dcca4382b305e22f92182c30705820c9c023813106a6045495388d910f223844518dd707720fe42019471081e06cc46b8f2f111a22aca4383050af63afc9258a3717bd0ee65a383b91695100e5d48bad0773498c1d9c19709b50d4e08a8a6514d2100c95385490c1e0eca193c2c1008e0454a598dd704d2045495388d71e5e0c1c098804706a6312c51b8b51098619ac8c1832686a74a9c47088a311b2375c1fc8ba92b6a47844dc844b06a608dc1dc863c8807292453083f91bad0b061838131008e04541e684030582294452a8dd707122d0a201c131008e0454a5982c1275e375a183c307091204c402381151cc6395425c840316962b2c3a2860f047a50c225cc8611bad100e1838115008e04c473192a71bae235c0d684011e5e521c51b8af0860f07642448131008e045425c8307254e235c4708f2f114614445248b4d12da25a45a596cf09b62cdc3078dd70dda09044319217066a030c51b840316a20f543b082a08a230f3452a8a570c1e375c90b8f75275e10142958bee860f12e4183840f236e51c40df8bef05da280a183c13109120c1c08a92a711c2228c46b8f2f11b2011c1cd8dd7234209a45308bad1312262cb6784db166e183c1208863242e0cd48ae44f9834a2c1a183c115254e235c44188d911561d141e682830b5a0c1c50392230e4e1cac39792172dd610141628b1b156512e62448047022a13e495388df11c21e7c4518511169a2d2c25c8b448a2307640988047022a0f3452b890d12123fbc52744f98c0a122439f811509f2521c1b9840f28e2070c95388d91156375c18287630aa252b427b8657029a529c33d43058262045491186251f7a3cc4b3f800f0dda1b5c3b98427066607d42be83051c2d13e62448115008e0b049538dd711c209a41fc89b911462eb425cc60f126d1236162940689173f1c535893714c512264cb8131008e045433a848908620a048b2949d0e860ab4014815312c24642244c131008e0454a598dd704d216b495388e1114612249d78b490f622d12244c3fd1b7a26e212fc13b029a1d8ca5985530bee1cfc4668f5909d2428c265907521ce07cc87141558c5a122c0aa4217a32211c422f84a903cb3f14017413180b6079402381310f1a097ca69821682cb130c7be929f0282007c0b2443da13214fa206c283035d014602882ac87b72c9490b43cf8ec20b1421e41e5879e04c40238115254e07946eb81ad100633644ae83730ffe567cae341e5822a011c0f287ff15a5079608a92a711c2228c46c88ab11b6011c569948703ca281c14088dd08610f3e02385b10262045495388d9079e0f6c8398b671bae3cc4a4386ef26f50f6e08a92a711b222341ed947103660b046eb83ff19b225748308ad487b7045464643cf8cea011c09883ce87af52744c043cf842e46dc63082ef086252741564217822a2b4a0d7c735035d04c62e685bb022a4a9c46c888d10f222ac12a85c70312011c6eb8131042e0f3c1eb907318962d2c30385da87af0e1c1c492a8879f2dcc6338b6316ea152c1d9c37327fd085e3128115254e236444688790e8a09540c4839b058246841e7907310523cc490b8841066a101420692490416218c10b877528623ae44c88bdb17920f5cae34131822a375c95388d7110623643a281d9008e0e6ca59826906a62d8c8f0845507660f3c5a4882b0ae618443e0854f0261) (ReplayFast.packedGroup 6 0x18602b805b0e6a1e6445680790dca0d6410b80c1084650947b289c31d7a0a0414d9361131a00ac26688450cae59fc33f8061294d01e6634805700b6055403c80c18eea030482c406d80b601b4294960d077a01842bc407980da14a4b0683bd03020184014858d0af101b639a88a511f21e64456872b0cae59fc0308579089619fc9fb95e880af0c1c03c835d2e950116024812500ae01140e59470808b011403685ad082e03542a9849b105a0ef40ae94530f360b2414784710aee166c0e481e482bb0cf464b4057824a0124022804700ae103c2d684050bee1cfc33a8353105a05740e79191005212a40d686e51d22107c14081c59a6204d20d6c735114a23e4202805b0cea290416d841b1a621ff202bc1250092011c2d68675008a17dc02d805706e646dca38918b039a0bbc1eb8fbd02aa4d84b3f807708e206b42648f21051d06b621f8e0880af01142fb805b0e6a0d4c4748799036605743f288ad2322112c0aa805706b23a442118281186e08dc33f878f2df207ac32c8127159105563b980310183216c2134057905a0c841de40458aa61cfc3b082c5290e19ac6e3806d160e527416b873f0089012609280470092030402b840f082a105c39f86050dc6107c7918469027626fa02bc047024a16b439f80490182103c20b8415080a1cd463481ad00ae0af41db83af02aa0b4427b87310276195cb63844b09525c7c2c7415598d223a445186052cde26343da82370c6e323ca1a8c9a80af1cd445288f902aa015c10b898d0389085e1ba82f0838b0be4b63813b05b213a40178079042e03620aac675038a367c0aa82d10e7e242a0d6c6050e7e0d641ae841b035a59bcb24810f05a2542a114c605029a445cb6341ad86b20d7420d92a322190306024873f0e6a03040d680d301aa093450b8f2d06b223a43b788891126228c40983df0df24cfc114817d1cd908a61268f2d01a6035439f8a1706b20f7c37c933f1866166c37182291e7a14a43928f248453189450b834b01a6181439f90c7077a02fcb758229054a1d0c21082dd010a0c245c68b8520d22e221efc2c5290e583427c41ad8b5a03040d686e30092016c39a8c69042611a447488a308b2108c11b83df066e0ef4b3f942f02a230cc29444598dc60d5c8518a0303e712f4bb541ad8e7e1d84162866b20825834b018027285e097c7ac40c1809218140d685ad0182034c06a8a17244e0d643b981f3037e51c20f9c6f9245a590c26682d1005a00ac6c940c18c0a01240d68735114a23e447488a318d207cc21182370c6e329caf580c087bf060403085572d8e12a417c82db0c6e0abc14089e7194d0c86b3f852883e7428c0f994711f7a0cdcb3f82d1042e30ca0f9d0a306b231a430281ad03e6071419b967f0a521dcc2138237042e0c841e087430c6e329c060c6ef01810b460a684712d8d085e263845f2b2107163028229030201842ab81c483e718141de960d045201840e2d55d2d8d06b63b082c5290e4104b018229035a031c1268a17040a1ed488541ad8cd6060409880310846095c867866d22bd04c6335835d2146433c24c404980921cd433a88a5119e23e441981310b5a105c20a94b30c0a06b424b81c509d20f7c0f986e51d820b9c29e90f908b107ce24b8605082e06b40e284e9082a07cc26484cb01b200bc15e82d083e7181420b81ad038a016c704843f21f21dcc36f842b07ae07cc10b42d180b632e403c877305a10f7e20b84050aa61cfc1ac841b21461324704860b21f21b7c3c881558e861e12098c417080a52cc3b082c50cd65bac1af91ad0c0a016c0d6882103661bb409883df29f23102024c5530cea0554261942f2c0e01241b7415582aa285c1ac923082ab16b4302882d035a0ef4b3f8497038a0552024c5530c0a1cfc3b082c50a7e371c8209603119a428c024803108461b3c12b90b705ca0232430c2c5280e41f482043058f1a0c12420c2571dc9208616295e50e565aac7de81448a7f0b143b090411c0658347de85ec88931b8c3c6901b244e3e0c1ab90a30a7e12f44e79386860b406c9138357060a428a1b7c36f10c20aca13fc46d013e4a7a138c375057a09c491f827e82a31b8c0a884c1089113965f08ca118862e2432c882082ab0af4017853d08be0552168cec107ae0b4224bc14d09c9097e335849709822102024c8b10ee6217c3359487058a1d8439f805b21ce459412f84cb05a246440248b06916332e4212841508890dbe1b78861965a0714274484188c61122416cfbd14620d4a288c511226520a63a7861729ed205639a8a2e8ffb2b0c8268ab4891b0b143b0801d00ee11c4b1e82d70e5e526a1bbc377021a1232092c5cd02491f062b6945f0a8e56ca3c7c6bd17d9144628888b087031cd47ad8799071622b443d895e824b171c02d812525da05cc2dd83812e1e51c40d9804726b61e3c2d58bd917da2bcc377920f29662f822d5c3fd07122e4c5c68b850a171bbc8284381a5da01ec02d804708aa16ac1ac83810b562f9c5ec8bb518b22fcc8464381870e0fdc1c08c4f1882151c285462fa11a2ed41ff8b108b572f3c1fb8c3c88ab11545a983f9176911561fe83f716d90f3e6418bcf0c5e2dea092c5c70b7605cc976804700b60f3c0928be7191e329c35e85470ea616aa092c05b008e06241cd83d110564bb4092807b00b6011c39a845506b2)))) (q (q (ReplayFast.packedGroup 6 0x2fe8b68306812b011c022970f25da003c1fb8c49070e0d6402d862f142e04942118257060e084c6278c350d7a281c377896e808b003c976812500b6011c9ad845506e6103ca389487036601145f38af316a62fb43c781c3296606fc37783c517c20abcace89e700cb2304ac94045a8e206cc02383fd070e2e3456f8b9329664e643778b892b3a22a2007c00f0f1a011412c8cb9244e534c9238449060a2a22022d2ed001e049402d8047008a01945b48f4080cb011c092800f25da01143c6835904a20984585917f081e491c11b840500b61cd45b48065179e2bcc5da86d101822f842fa88cc80cb0194140809526320c1c62740958e6a0aea032c6e506b21cd475e8319010a0b7403293fd1621019639a90fc808b4bb40238125001e011402d85bf1e8101169768047001e1e34092805b0e6a02fc03294870f323e2c0228095235a1cd43cc8f8b11d221fc06087c10cf2206c5488b1111ee310204ac04700b61cd43cc8f8b008a04941cd91ad012a1034060406580b6049405f92ed001e1e34023839b020e103ca3884250b66055403296fc82ab04941b98481059a3ef402d8157008e0554713909f14e105561b9805b024a055c023839b09023ef416482cd1c4e38c484f828300ca2942083c04700b6003c97680bf024a1e3439a839b0f323e2c02285b300cb0304032829f05060252060ca7115e623dc5ec40bf8b7e003a04aca230fb501b65e7881b187901165e78c3d21622dea007c0950ec6003c092805b008e1cd4022806d0ab217ec42f88cd214622c43b987710f1609c40608799235a22b41dc93572e2a4e64140838b13b602fa060d4b300b6034459681a504fe4f8a036c095001e016c023873525da01b43cc88ad235a0ee406093572e1a5c52060c735114a23e4474887f07720e449ab85f3299631da05fc7350f3222b40bd95e90d7a44cc0c085f280db003c04a92ed008e049402d873511d2228c8d6806d017e2aac63b83b318f902feb7b86bd2dee196439a88e911460b042b3848917ce29c41d98be080db003c04a804525da011c02d812501a201b405f9471037e46dc17782ed081e181c371841900261aca036c3cf02fa01963c787350f323e2c474887f077219e49d54045812a003c09280470cea0554976806d020e030420b841506b25c3c2ac805b02ae1d8c26192bb165a03648a88e1927b221841e180650089041e036970f0ab21d8c0bb80c1a35a0d6402d8f4102f60a04083406d8ab21d8c0368373081e46dca3883c10396030446690a3084a1dc495786d50b2a17aa036c05b1e8215643b1806d0bf2130c8e881770f925a84465406d80b646b439a87991f1601b40bd95e90d7a0606201862882ef2cb48e89151045a38641e04155801e049404a804725da46b40aa805b1e8205dc0bd82811d2105ee39a829f0a0a5bf42288f6a82ef1cd4474887f07220f3a0aad1ad02ee016c3b18f9b02ae10640aa8359042e491c21194530eea10540e98a030302036494a817b05a602841da83af2c5e00ba0c0c09b2f550556371805b1e821cd445288f90302101420a85a10dda05520c0c6e300b63d04211919d06ae055437c851b0a4203540608fda82fb1cd4474887f24c613920bbd1ad1eca5094371805b1e821d8c7cd81570df24cfc0aa835900ca0b6c18c87b727b23af485b80a11cd9055639a83cf245a05544748799095e1e3c4498f8b00da4fb455e8b890506179a0aac7350f323e2c474889309ca0f3c036922d026315246e540bf88960ee204ac00f024a4bb42e94061a8ca4e6202bc3d11ff63fca007d2ed001d01261448554805b1d84301805b1a6611a4246936106ee3e32013d5bd0ec234cc162805b091a263401782ad06ee0b5c2548578801f04940238049005a180c3718c61004e103ca3894872812003cb3f86d708d2211428d84f2804f009c02b841701aa034c39f80610ec615440be82712cfe5854371860300b61be41178845267e27a47aa850d00963af2030c02718c2015c06a80d30e6a1be4634933f093601841ac945300f308dc452927311f24fdc653406180ae105c371860300b61cd423487991f160184294872b2cfe15e4090806d04465a9435f84ac80db2f9c5c682832125018606980bf2c1a0ef4117857902ee0c4a02bc4170c06016c3b082c520825834b01817d091a50a2013cc61004e101402b85ad0e6a40b4634807880af19ac3b082c52dd61cbc39f8dd90dc6180c02d9429012a0c1a013c6e30c06009c1ac8423284a3d9413189c306d9009e0138c610dc6180c23485ad18d201b2013c6e30c061cfc02d8761058a19ac8208027026206f42118477284a3d9413189c3020213f2022c4050dc6439491693d905020b2c0e2402d80920494022805701aa105c0169471290e5024110967f001e534c3b98844805b018420b80d501a6016c37c802d0dca0d6482c945304460cdcb3f86d728b613341448578805b035406986f9082e016c01687730ef6109c1118337077a59fc15e8f3d241a284436f402d8df248b4266802d0ce208ba030c4170e7e1d84162866b208258341df817d1b8e2c241ac965526e656f43238b070dba1dec2464057808a012409280470e6a015c1b9840f28e250240aa967f23b2003c1e088a518d21b5c3a188f923cd015e0238125009201142d6805718d201842028735114a23e403cd5eb0f09) (q (ReplayFast.packedGroup 6 0x1b4643802c80db00b401390fb018205cc036802d004e368c00780e71926322c62d94751921039e00780e717c6329463c811504ed039e007859100f60d64308800f01ce47ac202969f18b230e2073c00f02be039c63f8115020d05de202969e82e7171c01640c18ba200b2036c02d004e43ec013802d018201b20afc0e70dde04549cf406d805a009c2e38da30ba20d64007806d192631ac5ea8b27022a0ffc1ec406d8e9e003c03680e6820f151c0b9861102bd01b600781150ed6235c79786eb2e1e01b43a4836b0e561c940bb40e7994a2fac59e8c81195204bc28540c18c0e028c375835904aa47ac33d93b523260814207828d026616d2036d35f051e0302016c027133e00b42e58027001e1e341ac917f2036103c6e68b69256e01b46498beb05a22b1a016c027133e00b4013800f25da0d64109822f020e0d64ba596b701ce174a083c00f020e04547b48c93195209c62978222820f041c11b8423080a09c488191a484e3510c6318c93195214bc30894ee845f2f8c55f83cd1949041e08391a5254e0b4c30888e1126a09c2083cc63020e32a20b7cae325fd00b6013802d25da05bc14e8e9082df003ca15816f194a324c59e8beb158e18440c7416f801e04548d292a711c2228c6eb89430f622bd2016c027001e00b497689a7256e01b46528c93167a2b1ca07850e80db003c08a91a50ae60bc2016c02706b2003c4d392ed005a01b408a92a711ae238479788a3132e488c14f80c1a7ee328a036cca519262cf45638ca929b2258caaf4027804e1734013878d056a01b412c922719720c14a698a8880db009c2d9806d056a009c160816f0f1a10c406082910cca1b848d984a9045d0ad67d4806d004e1e3408a82c120361f849138357080a0ad2178d1cb17950b0600791051c2101b601385b300d90a86a0882c080db009c15085cd0b7e27f4036416f8e7a05ba04ac79d1fbe425416d406da5da02543c692ed23664dc4225828100da0306a38840f1f7a0cca036d3cd11d221fc3b788231e8201b4a2f80c0858314ec6c086e708d62c3c32942a1804e1734976800f19262fac0138095158e4a6c2df8c80844329c45798f4101162dda03cc28105ba3ce2013c0790442009c08a8dd704d21ef415087be844301e4007802717c62e2c1fe8e1082e71d14308857325e650c203cc0792562009c03c92c302e604541108b491bae37541fc8bab054351c497291b684431d1408a8611242e3cc4a1884050dda08dc8d993711326108c23984610592291490d4173804e0f3403c811502e61d1408a82a117061bbc798876b16fa237c3cf85a304410a863a281150e660e6c308876b242e3cc4a188f7511b20cd443180ed1bae002c1ff94fa80f3009c03c85bb235a003c2338745022a1ccc0b98be90dde1daca068f3111b21014307928117ba415c577930f25a905ce3a283fd20ad01e60138115001e01e40b982a105a60ff416042d397aa4e845f442c1888e415a150cb8127422e3a03cc027022a003c3a2876b11ae238479788a300f22f54aaf86111d122fa449b86ed0ec2521c1508bbe80f3045400783cd14b22ac41fe8bf6804f4bb4013800f194a4ac401392ed171a2f9c1fe8739001e3294160873d23661994370843700f1009e16992ed004e003c9588bea85a74bb401392b1235a003c5c883fd0e7209fe0078ca90dde510ca7b9251114a182c30784051186327c2ac91d118c614bc383834b084608dc995422f845e14a4b2b82d882df1d8497182c50cc64632013c02725da05bc5ec827f1d12557c37694f117d909fe5ec861111fe228c49b8fa9178505be01392ed058205bc3b089532b7a0b1486b92c882df171c39c827f00f301ec8d993710cca1b84239846105224b240b782d328e2289c0878c6900f206c2169c529255608ba160c97f0ba5009e976800f28562fac0078b9107fa324c01381730581009e0078b9107fa324c3088ac724ea318c0c78b3d0c0e009c168d29b1901009e0078c93004e0b065178ca882ef10140bb42bb8cca3b02157c5f909861f22152c271177d0a7e14f83cd15de20045ee429f95722b1426d93b71f6d0a3e9af83da826f04dc33494e485131524a45907b1e86112c69c413788ca04dc86f427f87fa16ac5bd42719486318a128c6650c4d088e308821684432dbc232866526e20acc2b092c8842f18d44b193f683d714744b940b981720a4a0f2c90517c1074e641812f167d073e9ad94ba83932dec0978ade838b0ff4206417b8a8e1d3c308817a818318bc06041bda5fe040c22584af2ac506b614183fd0bcd069623492ff229e14ac2be418f87fe533a0c0c451070105f60928389144905ee0bd81970326497a0bdc5470c6e3e9c44f818f2b6105561c38044827b503c4fb41258c221d3ca248a1d206102fe4639224808f19c40e184e91eaa02742d240458d7a281c377931913ce22a445583311e5e230c9fb87030e0a18548f1400f801e016c02380450f1a4bb404a835922fe406c207862e812b4d6c22a840f0fc252ec5794045808a0d64007812500b6011cb8792ed0c5e285c04a8be702aa10141098bc30a5e02fc5f6878f02790556023809500b64bb40078be7008a0d64b87862f142e0494211823704ae0c1c1098bed0f1e2f0c083c6ef029102560228359008e016c007970f25da18bc50b838707ee02542029319189e) (ReplayFast.packedGroup 6 0x2a4267976b093e015c05990790f461ea442687ef04860ab47658ec91c8616ec1d742ada0f21ea43f782430f46215c3d3805906ae099c72c919f1cb6395c821946d24ee3982133d0790f521fbc121882f0f461f0c42b914b0746005408583d11d6e3aec75986c1119102ce072830d01d2099c7628eb7036e117476389f51e79015e15680b301ca0c34074826707563adc76b8057278243c2156d0790f461ea43d387c30fde090c1568331264239641788e56855b394c8768eb084cf03940748e5a8497095428f90a3049608b411984270eea080c09987e108420d641ae80050f6a02a43b883b7055a099c79e86d50da622d2133c35904aa147c85182330fc2109c3b8822d0eea1ed41ae842101520014125820302660edc156835707e6099c37c82bf0645099e28f90a3045a08cc1f9835904aa1f849f984270ee21dd43da835d084202a40028e0d049601a41018133076e0ab413382c506fa0af47e185930ec90df61ab8001058d0b1602d82c5057e0df49df42ad80d2016c16b82ad2c42130c312424b80f6095428f90a304620d640ec84af041608cc11687e1084e092c02d93f3279a1dd43da835d084202a40028e0d04060484099800107221dc43b98189076a36346cd8d551ada0eac198805721e21b046d943b585ae0edc09183b51a9635346a487f91a850ede71b9734876b076402d82ad024658845ab868d076a3f646bb8d731aba41ac6ba43b58fda0ecc81d8d611ffe358a1c8c4cf0312016c16482cd13e20e446c38d471abe35c41d98fd88723182c1c88db31b3635546d083a30cf22e84bac838720f50e4630583911fb2360c6bb8d791a8a0e8c33c8ba12eb20e1c93943918fda401c1c88d9d1ab235bc085914a87231fb44299007072235946a18d67229600549a143918fd61f5c3f688530c160ecc6a78041268619e400a839087671fac3eb87ed200e042c6df81b90af60ebe2ea86248723116c8e081b8870303ec2938654839307245a9437784ae03620a6c14d1319073e0e7935b15e50dd68ea864726b10dbe2c283a320990db637787511e5e21d49e583a108850dae11989cc86a719949e882e9295227e44ab431d8a96185c894404f8dd219949c482e90ff60c740ba804e867b0aa414a802e866f28cc524885d14c50cce5828b612906300a190c7df16c10c669438a34861b03a40728ecc85e3017c041850920450bae3b9848485bf0824102810f1f3d0ad60008052855f1cfca178b06853f00041a7412d98d2014c9af412384de016c156407194260fc200cc09b00322c1403884c30dc657dca13871f0c3e187421e89ce80e3026c00c8b05120a2fe40968b6107f230ac160829f184e048c22580712342163c8e888f90e1e4722096c29f184e048c225809b00322c1461584c30dc6040c29582df185a3db403896071405048e04d8019160a3374261914f120a309c94f8099013e3df414f80712c0e0dbc33582ea8137130c17840199856006461384c303b20a7c038812d165a474404d860b0896048c89982dd22ea30b4335800705661d7c15782e905de0fb40e6950316c239d43a082c1181e5d8c5d28a4119950abe59681b317f2387c157960b003a1a545d2412d8e6a22bc456883f11da0fec5b087c717f1048e87a911b185619ac61684b927ed026e59691d1045a182c26186e31b9205ac7be929f185614ac07b80d91eda3de461640718aa615646078c190c223a2432188ff0896228c8d58f7c8033130c2fc80710cd605d400c826f013617ac39087270e5e15846f28e810cdd026e03884c300320a04335817505ba001c37686e31eda187c15a90cf0bae23e4042809b10161a9c5b0407183b20384395807123a103862fc86e30e921c2a038c4c30dc610fc38f86ca803300645d3807080332d8420086e313aa2744186805b261a2e9461582c1063203840d7865b0cba049c096812300310c662ff87010a7633ac8bd430d88021b8c0ec866b242a2e9439c883f11d21e64407879f10fe3e2c9868c2b05820a9418682dd010a1b6437687070a56194c22584690b9a303c7a0945e862740bc3968190861317ec37184c31dde5b7c9a687210e5618fc4e74307a1ea347c90c43058e720ffc41f42f188d61fec33294110dce211487a91d5019614d470584f5009a4c72169c5470e9a184474486432bc223e447d88ff10f2221c45189f70b0618dc01f88e308fe42aa0c5c6110a8e3a24af088f911fe21e4451818b13ed0b4639b883e85830a0c02d8ba4851b1e3414642b58c16186caef8780854b0ff462a428d8e7a0a3214fc6ed0dde3f44616418f8e721dbc3f3818f1e1a5302147c8d911ae22347978ad6851b1b9c799427f8a361be213bc6e1057508be1ac829d22cd05162fd814482e75c0452e415f8052007415641078e223d12000c05b000103062378ad90d0501b69839284805b183c7d19262804f17e43f9400f8182136a000c02d0b66009c4cf802d0b7601b40078767045e041c1528027022a0bccb878dd71b9a076429787450ed63dd446c88df11c2184c435879f11460002083c02706b200b408385ad01a1041e00787670e8a08bc08a85ad235a0bc495b87a1254e151446c88d711c221e479788a30ade458414f40e7847a2ae2036c02d256201b2060cfa124c501b600792ed004e2faca15802d001e3294b878c4d07ee46b413f402d804e))) (q (q (ReplayFast.packedGroup 6 0x6ae1568267190606ac59f8b930802074c1868a2319290c360008c2d078e16ec56442f18f3215241b08f8b10f637441c794052ced0b162ff86e722f5083e02d8bed0002083c61642ad800230b402d8bed078e171c56441ab84ce06ac0008c2d0b9a083a13cc7390f3106ae1568c831726016c5f683fd0e7209e46538001185a06ac65486e10cca0f1c56488e911261d4415e8ca10bf6348c2cf42bd8c1e4fb448e94f683570ab46418b9300b62fb41fe873904f257a49ab81aa855b016c5f68279000230b40a1820e83c31bb40f083dc84f3016c13c427d942630ca13ccb9317da0ff439c8ca7000230b43a88279119e313c797890519425a34307840529ee1bb499f8c330cf6083a13cc751130a101ca619031192a328430584c32c31099e02d8bec849718344749273112608dcae2421b85ba0856140835921a5083e1e38ac8841b1ce400541ff80020f1c60741b99e563b0201ccb05025e303a019c033007234fa0dbc001292904fe308906f1d11042e1cd85b90b961014203878b10624a0c54587270e52109c0dd83ef20ce565c7ab8f2b143d0396377805b14d61cdc9e5925111f20ff443c8a57289e5b9455f40dd8aee59a2061c83714d902d653686bd14dd02ce3c78bea816308f431e408f94363bda00ac0150a320d5c125835d00f626644d682310fc247ec2a184a10b76129c31296070e4e3794ae8811e80af03948434015849609541ae835700ae005403d80b51afe35f46bd808f1b0a1bec6c1408fa0b61a34a36885910ca26cc82d85270a1210d412a84270ee61dd48679107096608b426784210f6a48a200ac08f031207641ab8015016202cc29390a304161be47ec868d0fda407ca3640b3802a01ec047825506b20d741ab810b0fda1fac80f886513ba15ec2e680b301aa08cc1168231084e10848fd8625015217542678e428167000403d8015011e042c3f6901f13ba15eca3687ef016203b4284843500be02d4041805706b202cc09f80c3041e03746ad413f80021a3480f807b027e5d848fa832f2ea904fe000868d04960d5c6dd86911e560b1c13c86de821702c403d800100ae06240ec83591fb2082c10785bb0166150206ed1f51ab102c604780150a1210d402f807b00ae037406a85271b6a06dc3f685bb03120764058863100f60004041824b04aa0d641ab80b303623554107810b0486107406f813f03ee34aa0dbd01f23ea36ca09fc07b016a095409f82050bf6189209fccad06b20d740ff92110959042e6da8255031207642138d9b0c4a1dcc19a89111fda09f406f8d951a5606dc0fb8d6c81bb01ec12a818906b20d741ab90a3046608b411887e1084e366c6b691fb1aaa10841d185bb01523fcc31284cf0f8a17544328e42802b01ec05a8057002a369205ac24b04aa0d641ae83570a46428c119822d0462109c8fd87730eea108424f90b8802b03b403d8001011e015c0c481d906b2005406a8523016a090c10780dd1aa102d606a80ed00f6000405a80dd8b2a02ca05ac7e90a46149c6d5818903b25b5c6a885cd0b76083c1d9862522e235a40e383352066366200ac0ed0a0201ec1258255031207641ac835d06ae428c1058233045a08c412187e1084e47ec3f58773084216ec3eb886501521894267976b0baa127c2588d69002a06e2047c5bb06b200042e6807b011e08c4059408f80ae092c0c481d900f636b46a980ed041e090c0478db10a4e428c11683b31ad5023e37d8dae80af015c047806906b200042dd80b3830e440400e9396811f015c034824b04aa0d641ae81b1027e023c05a80e501ba03a476c8e010152428c26785230a4e3b5c7708435042a283442c408f84aa01a40d88057049606240ec835d20f21e8c3d288570f5e02cc047810b03ee428c4d982ad0a463b6c106920b1dae10d410ad1f51dbd08366fe843523ea3812085c10b04aa08142fd86010b761892085c08f0166062483c87ad10961e8c3ea87c304aa01a40d8813f00ae092c30581d906b20d7405490a3099e13fc291820d1db23ad472c8ed50a6608540858dbf037215fc324420d86b201a412a81b1027e0d7405484cf03fe062483c87a3109a08340348ce3221a13c4256420d886a12ca047c0b3031241e43d487ef0f4a1ebc3d1884d10ae095403481b1027e015c125860b03b20d641ae82431bc2083410d8e4b214626cc2918e4f011e3924054946d13ba133c34d94c91c85086e0c490790f521fbc0ec8de101661e943d787a310ae095403481b100ae092c1ae81f7214626cc291808f1d423a9437d8ea2811f023c6f78de7086a47d46f6408f8066023c2698ea91d3210d48fa8ea68167062483c87a90fde1e943d787a310ae01a412a81b100ae092c0ec835d06ae03642918527016639140fb821b1bc208446f18e8524163a1a10dc2ad04ce086c72c8e5b2416376a133cecb1d9210d48fa8ece81670d5c02b835d04aa0364293852309fe062483c87a90fde1e943d787a3109a01a40d8824b03b2090c05981f7055a099c7658ec91d9a37ec21a84d309650ab676e8e0700664824770426780b20cd443991711bfd02ce0c490790f521fbc0ec824306ae015c1ae825501b2149c29187a700b2092c0598267233e396c8218e6081673b3476886fb1d9d015e034824b0c1609540c481d906b20d741ab80d5041608cc11682310fc2109c8fd87730842) (ReplayFast.packedGroup 6 0x29e4418878b144a1ca40be8121072a297a06bc00101ad065623091b281af016c52f83fd133e292a043c0010006065404385cb1505021e0ca800301ae021c2e58a46810f172c02d8087032a000c54f85ff0f1a035c0db86eb22fe0d64202875116d229c41ff87391e82055c10d92510dfa333c86341b7800606540db8a7106c205cc2df8195000629c41ff873901ae3d0489041b780060654043828d153d021e00081b71412000c2e58195158e06dc5b48aab0f1a24f406b863100b6491c8bf8a711e8208dc20283ff08a21cd43a8903103021dbc41f88e924a21f9c437887f0de61bec44b81f109b215b40438547043106de0ca8003036e172c52e41b781ae133c04a85cb01ae022c0ca805b0b7e008a0cac05b01ae00041a78003036e06541e481ff086229d414e9095256a16fc51a815725fa29da0ffc00101ae0d3c14681b6832b035c000834f036e1cf4162800301ae00041a781b7086228cc531829d0f9a2924140878d0e660cdc15b834b05ba10942028a5b0dda264a055c1ff179d019e00094a51785008e7a09300800716cc02d800301ae172c3c6800100460f1c5ec816300ce2d4c923835920ce2da47a081571c42389c38086511c49019e01180030b960f1c5ec80d7070216fc5e78ef510f64f3447640238b7e000400185cb174a035c1c083ff18324a6c60740038006035c2e5838100020d3c1e683cb0b7e016c5d08157046602f49b8941116822e5c84a90b280070004001805b00460f3403385bf1731019e02d80030002008c1e68b9b1746035c2e583811dea21fc47094128047016c00180d70b960e0400080c10c322e9460c81270b7e055c60785471dea21dc4408f2f11061f9c0118067032a0a841af836301562fe2150c5470e723b9c38d82810cb24dc461540ab8002306430c80c107ea0fc47958405162638d4055869d0b021e220cac127000206ccb2588970326389a033c5cb0182000430c805b00062e9406b8381024e16fc0ab8c19181e151c77a8877110622043f380230fa61ce43c6868f0d2e3a3c5fc871b06be0e0c03381b32c96225c11b8d2f032610ac1668e1c80cf030434b838100b600045d2812718320fd41f88f2b068238bc033878d00d20b3c21582370c8a38cc0ce40678702016c0008ba507fe049c060934b1a6a0d640cd86bd0541008e02d8001174a0ffc0938c190c3203042c38195032607c404280671e421284252849f004613d46014067810a38f469d84ab095238ec71c84d71806019c35e8c2a85430ccc1508c2a8157389c34b8e1c8007172c00083cb0c320f1c06b838100b62f640b185bf179e3d040ab85471dea498443b88810c16220c3e9858708fa000c02d80c10f1a035c00083ab201a0e5c5e1808b01550eae02d8001248e4ec483380b31c4d0e5e5ec85470a760a842568beb08961442001c05b07960f1c1c0878d000201a40ce8237248e40343ce800301162f0c2ff93ce87030e041e383cb00b62bca1c0c001160a0f3402d8ae0846704a40938b9881af1f8480d878d01ae32e496590a3046608ac9c3853b1599035e06b80d50a7200043f0901b270e4e4c9c385230a3e096430080d50f1a406c1c080cb0f1a016c96583971df21ddc38f86d6872f16fc12c8601159a070c16f84ad0fea0374b3c42df80860b7a154c29d009d0a563328191052a0aa4b9784cb005d0e46171841107e50df6373873d2bee2412147c549051d07de29584af1efd054e025810f03ee054a1b8c7351e850d562a48804867b11fc32f869e81675c5c059432f8dde2c0a04ec09d06350c8e02d8bc90646000460483c70ba22a92191cc7d000230241e4805b17910ab67ea86ba854f1af43608ac684cf44ec3548dc083f33ff402581f90d5e418c2ba88e720524422086c10d01b9086e668877c842b130c18341ab8f164292075c6e5063e434c04e80ea82db51540b5866502ea0bbc23c85a681df595c94240c18182313c0d580ef02da083e8c582e92d4624a40cf83f30a42193c65a416d8356030462780ef02da07d637282e92d4624a429081a10c9e4a120b6c0ef0182313c0d5816d05c60d541f9820f03ea5cf2107c0ef035605b41aa842282db03bc0608c4f02da06aa0e9c6eb140627fc854416d8dca462c174872d1d81053e501810281df0304627841103561b9417482151d821cb41fa8047000230b402d8bed06c21ce459f83ff0ede208c1e3838f1592171c0e9400f847a003a060c1ab029e03bc0608b3f07f600046168751080e49443b786ed107a2a744c940ef8e6e1ce4641816d17d903060d5814f01820a9c5f640c1829e06ac37480ef0182320a077c14f0e7a06ac374820f19421b2c0008c2d080e1d441fb87392b4e494430580ef0dda57d45bf96310679083e0008c2d07ee1ce4107830d194d083e0a7873d2bf206aa0a7c20f00b62fb41fb8ca9029e328439a81ab000230b418690fb194d053e0d58ca90e6a0004616821b19062da4653814f167e0fec156414f995206ac10d8c8316d21cd40008c2d029e2fb41fb9111119d053e2fb85c7029e0e5c2d6882d06e21da210dc267064617ec65483f706fe1cd40008c2d0ede20f410d904502425bdc0d9905c84370fdc0008c2d06d2086c0d5432399520fdc2b28735000230b41b481ab03a61dbc10dc823107a0e3c10d83dc861b1d4420394c2855b1f6446791111941)) (q (ReplayFast.packedGroup 6 0xf2c02d817f01ca00046698665133e4dc48d9974f201a0a4422589e100ce44f41c0417f80023cac1f7837b06f2167c16383570061056603c83a107461014000815914363abc795834726920fba0acd64b07e60fc4795872d06f63c040bf86d301aa1b2442240e580f2021c072810b078e0f2c02d8be68217000456194e300b629aa072c5c500f2063c1e3808710621d6c557874325062b041b08739154a151c08583a302b20394acb93cb11f2490447d415980f2063c08583a3074a20c43ad928300b60564072c079031e0f1c0438aa502160e8c418875b155e1d0c392872725062b0415980e51531056603c83c7010e0004acb86251dfa3c6440c801f005209b40ac8eed07163902085c079031e0f1c04388310eb62abc55285470e861c94393928315821bbcaf0959702160acc54c410b8a8e0394085926f00e9063e043805b00f229ac9418be510621d6c06bc7270b8a035a0aac78b2506021c000866706b2491c08bc225284a5b849a540d78dde2f4c0b1878b0e760c8c39b85472bc2182c83980d700ea3bd443b887b1e5e23b49e581551699035e3a892e7239e2ebc20392510dca09a203cc0870002035c03c818f022e309a0c7c001079a063a08bc087000201e408b819b16ba0ff40c7419b90621c940009283184a1e2cb728c23004a0e1c0c7c05b173d05562028666822f021c000807910621d6c60980d7022e2e7c94d85c50645045e00088310eb6304c39483950b8a0484511832280f3016c06b800b10621d6c941800100f22e8c60b81170b8a303203cc0d700f2002c0c7873510621d6c000819b17360554474887f0b8a301409581ad0f96498c5ac84511822009c1504155800226f44e081548337035c03c800b031e1cd43c58001033605ec5cc89bb136e04940aac3fd02a9066e2e2800a831f20c43ad8001182a063c5d081170b8a302a0c7c00110621d6c60a87290f160e542e28121144a302a005c0790016049e02d81768017035c02d8001174a01e400580c10e9a30ac39a89d513a2049c5b083590dde05542cb8a2f29ee49440cd838b1832183c2028381184241640c7419b8d7a1cd42cb9259050214bc8b38c02824f000402d8ba500f230ac00580c10e6a0b041fe85968017016c03c800118561cd406b8ba5024e06dc5b0800b070208f41ff9203033506de335873500020b041fe81ad114a1dbc607889d1046066c0cb838f038a0d7c38990af1cea184460c400b80020d64211840500162fe42099089012e0652005c3f700161dbc44e8823107a066c875819705ba206c14090d2824f01e40008c2b174a1cd411b812717f20fdc005889d03370004acd84db1806006600c8c20824f08dc03c800118562e9439a80d7024e095c1268195201a0ff43358efb2b3607fa0cad0cf11e9049e11b8079000230ac5d280d70e6a0e0409383ff0ede1f9c0f88085032a0d64844419580020e0439a8ba507fe229444e94d9183240340d685ad181d05de0008053292901e602d80d700023ea403c852b02ee4a0c418878b0b8a16e43928743094e1a1c34182190ef61ba411b823d235210ac213966b06961014197895882ef01e42958fa901ae00040ff817726e20a741488b41043606545aa840117360e041088cba832b05dc00080d71f5207fc5d29371053a0a4415180790a561cf4aa7821b17462d5433181950e8d05de00080d7079a282480683fd0e723ea40ff80790a56021c0bb819b2b361ce41fe83cd0ede20f441188a51186000411b819724ea182c0db8bf90036183c61041b790360c0417d87070efe43aa0cdc00101ae0f34504900d07fa1ce47d481ff00f214ac0be929682ef0ff41c09363047a049c04593f905c101e67d480d70002066c0ff807902ee1ce41e68a09201a0ff429788e9114606dc0588380836f14bc000932b24ea08dc305860f21c630ec610417781ae3ea40cd81ff00022e943a293710a5e0a741488b4104362d5420083810dc246cc2cf89e1036e05da10dc001174a14bcaa78ba30e660aac995927523662e6c0cb823d0c16183c225846f0ebe12543e583812652301a03cc00101ae066c7d48359069607fc03c8ba516821ccc9b8852f05020a44164954f10ba2e8c1c0828b17360aac65d8b55042310144f091b280f3000406b819b1f520d641a581ff0e720f3480683fd0a5e20fc3cf87070dda4dc403c8992833720c439285b90b8a4a0c7d480d70002084410c819b0326065c1388001043614bc150c001172e045c5fe42719a7a2c746aa42198002086410d817b17360ff4b728b5884372fec60682711809086600082190e6e1ce45cc4219914a512444e91b917f9084625491b283ff00045cb83cd180506de305860f2bea2e720bec44b2365045e308874f0d8a042443c81932479042693e86c481af00040848a8300a629fc4bf80d68213171406bc0011232021c53e8a7701ae045c54185b914f203b63a786110a8e1cdca248a23055623a4a7b9031042203b44448507066a04242c2411781ae000453b805314fe1cf402d8a5f022e4dc48d9829d0dc2112c235948b14f64b9c51a815726364a2497e411780021d1402d805314fe1dcc2cf801d2946297c39e808714fa29dc06b8737114a415c1c286c1215e29e43328a810c1612542ae91590ebe045c2d440d78002035c53f817d00a62a0a0bec00114ee1cdc0438a7d0b72) (ReplayFast.packedGroup 6 0x1d7cae8852b0a5e1c04033800f1dca1b8c4ff810d07320d2463289b328ed003e02d85ad015612541c08f4102ae08f40078d311c5633245f080771b16420459d403d8ea20f1c1e58bd902c6184401e86fb0f02578447f854b11462f847dc8069070100f61e383cb17b218443a8803d00d22f842a5889880d34ba42fd81c702421ed41028fe50156496c2a993850a3e06ec0d38a05084648a41f9403d878e0f2c5ec861102c60e0411e92611cb63974055923b18c2189201bc05b00f20f2c1e3815901ca26bc0438237006e00f45ec81630eae184431d889f1136221c7978f870b0a16247448fa5028e2f842a3854d066a10142058bb501564084491815d01b6098a01ec0790796016c1e3815901822fac01985ad006e08dca15803d0083039402d80790796019c11b83c717d650ac0ac80c101565c5431e959b113a22ac4358879117a4cbc2b4856f095e2f842a28f41254a095c51695ed05024f1422a403d80f21d441e583c7092a1d7c07285ad015618f444e889b10f23cbc01e839d008215142d4860b03361e02020c71b0cee15a201ed69f188a1e0c305832b17c100de11b805b00f20f2c1e3803302b20304072852f0a5a1c0437d8067006e1d7c24a803d00820e8c1d3868913522de45f04041892a15ec73c848710b2219473c82370ea21a245f08e43098639ea01ec4950ebe08dc02d835d0ea21a245f085591e92430c2d4403780f20f1c1e5805b01ca2f6401b817b015500de0728079078e0f2c02d8bd902c614bc03380330df61c045f58469007a19e401b403d9cee3a5c6c486111d2500de02d8079079603941e3852f00ce00cc2348bd90eae058c37d87010a5608dc0ac80c1006e12b423e8493091e010401e9335232215145f086a30b0d00f639f85710079010600082d71cd60afc902403d84ce39fc4e482c91ce500de2348603046e01a403b84a526d615e4090819d0f9e3cbc744403380b650ac03c83cb078e056406080010292019c01985650e7e180c0bc85ad17b2419c0b184691d2a01bc753803701f2129474e84a3085e21644288457007a010401f8ded1cd2389c0fc84ed0596107c047403782c63a9c74a87570e7e15946ac84ad0332058401b847d1c4e1e942b8885108ae15342198587110a23441af839f096a39c2037c4ab0942356474e8037085e4524427885510ae1eb4037417980b601e41e5814900660f1c5f585ad00f20f1c1e5805b17b2058c03380e5000211a40c289391cbe12ac11e8ea702f20e020c2cb1d2afa4cd20bcc079078e0f2c02d80e50a5a14c4295806708d22f640b186030aca05644d789ab00024bfc80680f31272397c74a84a504763a74251842f10b2407c428902308ae0d341428e7d059e39a2079cb1d2afa0612019c05b00f20f2c0a48067078e2fac043818f0a5600cc0d685d300b601e41e58ee50c0e056406080e5078e1d7c24a819b2ba21064371834913fe217c3a8802f17c24b740bc868927d2064c66d403380b601e41e583c717d60524033818f0a56021c05581590182174c2bd875f092a57440db803301e601dc0f282631e9e089c08641e5849a0d22086c4950ebe16a499990550e564562079c75f092a574411b80e500b6021c00084ad089611b422e91e1005e2274461855d0c6e1c14305834b0b52239c16d964b021a05e4520894704c500ce12b80f901e63d040ab80231c7a34fc0199168836f021c03c83cb0ba605640cd80c0831f021c03c83cb02b20304072818f046e18f4450879f0e06174c0cdc6ed0731063e04380790796016c1e38159018203940d6819b031e0d2c9fd41ad80f20f2c07283811e82055c716419b8796016c1e38001031e0d2c1ac8709201a230c8d08bb50c1e07920c7c423080a1d444218c450dda3f445f0414980f20f1c1e5805b17d6056406080e5135e14bc0a4819b0156063ca44823b0482064c0cb8825113a230c7ee89370e12168c38787170cba0d2c28983291fae108c20283ac8337016c03c83cb02b203040a480e5078e14bc2678beb010e066c76f81ad1dc614642a185ad2441066e03c83c70796016c0cd88ab01ca14bc0c981ad0b5a24dc9fd8bd9113e22841a587571132209c443879f0846162438a87190a9a168c202867d04ca0eb20d6c05b0b5a18445ec419b8e7e039403c83c70796016c2978159018226bc4d5889d11861c242d1834b06521bb421190e3080a18f411d823d126e2cdc1c0860b1fc20bcc3a88611188a2f645f0866b0ebe154481c87910db1052607282372372227411b8079078e0f2c072852f010e2fac0c791b9113e221c267819b04ae18140a485430a2a14642d68e0917b23e1c5f0414981ca14bc03c83cb078e2fac11b818f237222843cf870902921bb439f84cf2856000445281ad201a0bfc1818eeb2be238520d6c52f0cd646543728bb5083e101c78b419b81ca01e41e383cb046e0524376942b07025a3c5da88a511ea073a0c7c0ab29124cb20acc68d00f20f1c1e5805b0dde05649e588fb11fa22e43cf819b035a063c5f541ad8dde1d548c7844305022074382418f80b6063a0cdc079078e016c34686ef02b24f2c059818f91fe228c47c887900f20f2c072866523665d3c225846f00ce02ac8dc81970add05fe0e7822082b301e41e5805b078e000420283a30742101c5da8159016605fcb2583f307e20dec158417f80f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a7cacd928f119e20fcb05876f089620cc43788230af23c1c8be8121065a037c01d80aa80d301ac2e385c50b5a2ad42df8ac30c2202d403585c70b8a01a42df8a47018629742008ac70e6a2b0c476907b1f165c84897812100b6019c0b980aa818702d403585c70b8a01a456387350b7e291c56185ad156a1b940618a9107f641ec295972108d23dea061cac715861f1c2488a9f2e420a0449b889d11564e6406088f50dda04fa05ac06b0b8e17145238abd016a0ffc04740b580d617142e385bf158616b455a854b0c1a01a456387351e8641ec257852b2e42180c23486e309e501a603585c50b7e171c5238ac30b5a2ad40348abd0a96183402d80670e720ffc93a8a9f1e8607dc83d406980d617142e38a4700d2228c047873907fe23a2055c38f00020d84541406988de17dc03585c50b7e171c56180ab00b601a4305893702d62a7a055c46f00d617142df85c70b5a551c0608a4715862ad402d80670e720ffc517408f80b6019a045d33900cd01ae2df85c50b8e042c4bf82b50e8a022c3b588d71e5e2364446806b0b5a171c54d8ab1273e557c3768ac5000e318425794388117171c08a86c312fe29ca035c5bf0b5a171c4bf806b022a1b0c53f807780b60f24033406b8a5e1d143b58dd71eea236446f88e10c16565c308886b0f3e228c704892b124e46e425784dd03ce3fba034c5530bda4644a4e942c80cf019c0348a7100d625fc53640698b8a019e0338a6300d229b40358a710b9601da034c0690b9601a42dc808a80d3019c53196cd14e24dc41408069022a1b048d986e114de112c4cf94a31492023c51983370e024a62047c6e10b3e267c23984610cca1cf403395f701161254145875f27d21d1c2ae82c90222046c17e90592ab901a6538874500ce1dac46f879f133e01a472a4067899e019c04785b9099e019e538806b00ce29b2047c5cb0117023c055806b011629c2055cfa914d9023e5328a6714c6122c44e8879289e4bdc0be8a6c811719d453296cd14d616e45338fc70e9e151c94192ed14de02d452f86590dde557caf088f911f6234445c83a9088501de535852f0cea299422880c3250629ba037d29f0aa646440a98b2c80d719d40bb406994c60764489890f11c2228c0438b1480cf3ea453140658d8e022cb824041ac9a1a1201bc5cd010d00ce54f9415148d00c639183f4801f0b8c0e9400380b60624018800317d60394007806700661154370815901824d4494e93cd0156112c3e581972b3500ce02d800317d61b8402d800317d606240ac80c1093a198c072873d26a24a74a5180ab08c205ec3a38bd8801f0624a0881590181000e02d800317ce01940338189006e19d401880010066003c3c7964b00821bb41cc8b1318da060a020c0012c9614bc5d2875100823cbc74487830f022f64202860b0c1e12541f983f117c25d34369936c80830004806886911824df438381cf06960c0c02084e1162616b4b8a4065811e016c0018be7006e00040c48031201a1cd40328be1120a0e040e7823d25021dbc44e87e729b201dc5ec40658312023c034835d00b6000c5f38037000200c48068ba50baa183c0378f6700ca0e0465c8f8904ae02640d9964b0386108c03594cd067e3e7c1f4945917b1023e02d80310c0e180c2fc8381039e02ac1228be080d3016c0018be7006e00040c48031201a1cd40348381039e08f4940876f113a1f9ca6c8bd900de2f8403bcc61098641d47a0926a80df016c5f38001031200c4806873525022274400406997ce0004806890517c2183c03480650cd63bec0df824d07e60fc410187b5040a0bbc397837b1a4e5604231815080cb1cd433a8001174a1d4406080b30dde463c1b6806529ed01a630787350cea00045d28751080a104c50994c313be0304059918f05fe1fda01bc00100b62e945da8407006211540c4900d0e6a1d4401b80c100d2019c0018be7298623a45f0937d206226143f291110c162f642f2817e80d3000402d8ba5031200c48068bb508aa00dc060866b080e1cd43a8800317ce530c5f092530c4d000e0c48002806f101c377918f0d7a4f2c1b688f9118220d438282f507b900c60c4800300b6267c5f58001174a00dc0348189133e01bc01b835908463d94a12803100da47dc85b800e80df016c4cf8beb006e01bc202838117ce50ac1ac8001174a1d4437290d3011a0a04042918f018219acb7986dd0dda1bd425796f50f062ed447c8a1310d647dc8be806680df016c4cf8beb00022e94034c2dd05d22ed431783dd007b20cc9be403786b2000401b8257012e438c21190a1040a45d418d403780b62f9c4cf8beb007a00dc3c740418002108c1268c84807b06244cf8032806f016c0c486e5133e0d64000800f0426019c29780370eea03cc2d68349008244aa01bc189133e003c0009247226a0104833400f806e016c03c83cb078e00cc0728087001e2f6401e81630c222ed40a3840711fe5a0c82788a30156152c49b8be118c2019a007c0790ea200dc02d83cb078e00cca1580e50b5a01a4295852f0df6003c0338bb5080e5bd4928838102de1152034c0790796016c1e38159018216b4055875101ca01a46988121005a2f840ab800110be1794310860b21465454b4f4069892a1d7cae880770336043430594fc801f01e41e581590182016c1e38033010e039401b803d092a) (q (ReplayFast.packedGroup 6 0x30ac40a8c18836b062403c41ada0ca0c7a0d2cc2b194a327c1868c4c83331b647bb86dc832f07f4850410587fa04120c1d71b04662be40958ae082a311740a8416586da4df2092d37b0249047e31b8405046e49ea07ed1cf1755039e6ea83fd07fe2b52070c6c3076103361538ac5018b1b0c060405f87f223a202ccb5f00a62d82013c3fb0c22009c93a8027099e14bc09f86f30de218c42bd80590c4a48ec2ea80c5047a08fc11c805f034e18b467d822d0462101c66f8d2519a9017e28f85231a1233fc041805f086a0332062c57b0c62016431285d5004e133c91d852f027e1bc43778ce52836147c2918d09018a33fa02cc027099e14bc09f86f30de21bbc31886111a260164673863927e2227428b8515111a340c68693f5018b10d426a40598c6208f411f823900b2145c28a8d031a1a10d4041902080b3150c91a80fd01ee33dc6578cc300b244543d392cc804f06640cb818303b218440d280e7004e06b444e88f929b2051c0dd81d30ba22b12013c6e30af618c42fc84c3023e0384236872b09d2474406280270439039e0d28759030619ac0ec83d501ce30bc0ba8f3d02ca127c35b40e7834a1d64335819701ce06d49fa920f111e1bb444386b108fa3992073c6110e9e4bb40f28c1d080e174407389a883cb0fec30887352002261411e85d114f5074e0f483fb0e6a46fc0768c74837706ec39a91bf0b922aea0ddc5c9158906b60cc819707f62234b4e93f5193906960c1819907f6067406081970c221d3c0d281ad11f2051c0db8735237e022a0dbc001185506b61fd819d111a5a749fa8c9e834b3f4463086ed108e53da0ccc19703060fec0ce86ef2abe205447c88ff106a21e444688a327ea53640cc81a500d232020d2c1a50b8a31ca0d2cc610ba22a9a0cbcfa90307060c1fd8197035a5abc44e94d90ba224820cbc5c5034a413447f88a329b2065a0d2c5c5080e4bb45fd418387f606744f581a5030603040d692bf18ad06b61fd86112d5e227447c94d9028e03b20d2c3fb033a27ac63187352d3a261444e94d9153e03b40d2419da2622fda0c1c3fb0dde557c40a88f911f623fc41a887911b6228c0c194d90332067454f81a58b8e315a0cec6ef07f62054aaf88f9106a21e447f88a303325364034819683330fec308854705a615ac8878636832f174454941938eb20dd20c1c74f22621daa077c66504920aec0d080ee82d7036c49b83cb11363cbc29788990e1a41ec2a3854b17be2f3406085f7028e32ec5d984050f2a248c9bd403f807e4a0c0c2403f951e064c05a8185007e18440cb403f8dde1d340c980b50306061448f891b27ee23e447d88fd11fe21e444388b90f3e228c2d180690b722a14543873713ee18dc2a392f702d6153c01f95e10cc22344350826b07521e5a0c9c5cb0309060e0c285c503262a3435e81830309064e02d8067030a064c0cbc5b9150d064e5428547133e29341fe91b30896490a0c7c30726e10616548805b00ce00044a74183a5062a3a0bfc6ed02dd05e6307955082df101ca98416b8ea60cf2005c00b01c905861848904818b00a469640a580520312006c6f50019012e02580a482bb1cd43b740db81b62f9c000805317c6267c0204159880a054e10781f482930d64475829d25e9035e43c888d06a901060208be702922f942e892ed0b7220c403380d7173d0526020928317cd01060a480412365052615a8be28083112c5a687330dc219940208aed08d62ef49b8828102290106020846b1779010626781530292264c7ea86ed26e201543a2873305220104568853c8293054c257937105022d345de844b0e660b7413780410ede23a479c883d10e2136400086ff173e05241ee80b482a74dc433286e121ea1b5c1488da90dda05263a287330082046e23d89e0822b0adc63d82b8808309a466c80010dc219948d9859f2946010423080e500f605c40999396821b118494e410b8e7e154412f8b0681f31ce4a4b40dfabe61dec896404f852a013a05ac05b175e037c62485d10169037e0008bf500b61eea06dc5d101c9030e2048704816b2a2c00083c717e9023e14082832d96327a045c001184101bea108be080d755d47c3406980b6171c03585c500de2a7c2df80670b5a01a405a808b158624dc44e820d1522226c7978ab5000234a431283510f0901be034806b0b8e1714234806f158e2b64b9a406f8b8e17142d685bf00d211a402d80670c0a01ac5618ab50cea1cd40378abd034a29740b983fd0ede208c05581210495022e03485bf0b8e17140358ac30b5a2ad406d8a91270a2af4061808f034a297406f8ac70e6a23a41fe808a81bf023c23491b2811f171c03585c500d2036c5489385157a02d42df8ac30b5a2ad454f9721126e53fca90889d095e06cc1898a5d011e25fc563408fad3a0ff404740db80d617142e380690c0a07642df8ac301b612bc06f8abd0076023a06fc0b500d216fc2e385c500d62b0c2d68ab50a9653fcb9081a514ba0fe41b88f43158e1ce414b806681b701ac2e285c7016a16fc5618e09157a030c06d8a9f126e2274106808e81b701a42e385c500d611a48a78a5d07f223a48d98735158d030e2e385c50b5a01ac55a854b016a01a42df8ac31126228c49b8a9f08d21b8c6a040b580d6171c2e285bf158616b43088ab480770fdc39c8e09095e24c40d9855323a2) (ReplayFast.packedGroup 6 0x2b46fb8df509921b4c8518df90dfa37ca0adc0fd00220004029805b015e020c4d289a10e7a1b2c06d815b03d24dc4331829105461a0c2258161133650444bf898f20ee26520b0c9a10cc61a0c39e84610e8d056ea09801081fb0044000805300b605844d28987131601f404080fd107220f4407890125c207a405e937112da0a040ad41618002004403f80810792582c4d8415b87f20c2a057c0010022014c05780ef81de272a07ec07f010245e2077c01100b60f244d240af8022014c07e82f31432235c797805b02b61bb4057898702de262c9c480ee815f004402980fd05e6236450c886b106a27bc0b09389015d058646c816101df02f40774161906a27bc00883c9136103be174835301dd056e332801100a603f417988d9143220d40ad805b00fe02044c38fe322f2262a0adc8d910d620d446d80110e6627bc0b0815b07fe1e620b0d195015d056e7f1895081fb004402980fd12fa28644b893710e7a2364446807f0106056c4bc917712ee05844ba81650f1a46f44bd41658c0600448ed83c912d90586041807f11b222348bb897710d646042e0897a82b71cf446b8f2f11b221ac0ad897523021b2c4bd415b8cca004412885f902ea1bb41a1921906fa550c0b640fd82b6016c07e415b91b2202c040807d07fa0c2c140801100a64dc4092c3c9139503f6008805311b22234435880b00fe020c03e8081134a268439e937105020c2c20083f91292262cafb804122fa263c48291bd133903ce1ff819c815f1cf411795f713ae460405a406b86fe02c2018c4e90321004600885cb02d60dfc0f68031130602bc035896700221e3403f808300fa1df436585fd142a27ec8bb888b1b9d02be03e80810e821ddc39f873d135e27ec51480af10224e0a018c06b12ce00443c6807d01022da437289fb015e20ec07989e3174e0ba407e925d0e8200c465e89af039a056c0978ccc81fb27ac4b3807f010601f450a9177112a1f9c6e789af03a21a4c32b8665050228a422884de81e701ac4b380110f1a01fc03e808107aa0fec4f783e107c626bc20283690e82275436591251f5a46ec2129029061e37c2057c06b12ce00443c6807f010601f43f288931b9e45dc4d78a150e824972035c01100fe020403580af00b626bcafc871f02ca02ee84b80b78dca0ba425b40af930601ac008860100fa02044fe8a2900b600044d789d507fa4e0c1418361101a20247c58833078e0e3c4f789410242278c87082610b6e005412e8a13270e14dc0b3406b8fc2004201ed5f90e46462a008c03d01e601ac0b5808300fe00f4079806b142a03f44fd9177112623fc092804d128205844f1801114161ffc4ea87510f021bb4b4684052d46260c03f83ba802303cc01e806b02c2278c092808300fe285407e89fb22ee223444e88950fce223c4438549009a02bc00880bb016e01f4907874f1f262bfc73294c9024247a44d78dcf04861fb480f90070906238c34c8dd082c3020c03f803d01e601ac50a80fd13f645dc44a883d13de05aa092c03d01e601ac3078a1481fb00f4079806b009a171c4a0406b80b6174407e806b01621714492406b824a019c04185b925da266c0358986824b020c03f9177112221bc447887b238a1e2c39d807d2a9204bc4838ef922fa248207ec5d1016224ba079c03d1442283c976805b138e036c0798a010b5e16f4191893302564712079c07f0c2e49b4079403d807a013402d878b0e7603f40b092e70249058602d81ec81fb1e2c0f696d102aa03f403f807d025e373c3f1887b13ee17442dc892a82ab1744033404d80b602c201ec05b135e05544b38a21007a07540e3816113d6460443880f913060ba4618902f1bbe01344fc403d82f628a402d89af13c627bc1fb803c82f7016c4d7815512ce01fc040817b271205920bdc15512ce016c4d787391442020c03e898307fa05ec4f1890513d640f48be417b80fe0204b05415582aa05ae02d89ae82ab01fc03e873907fe05ac4c1876f11d24e8c3f3881310e227ec0f78155270105ae1ff8739207a2884041807d22fa27ac03f80810f8e0596b0589e282ab112c041807d01024e0c514947908ea27aa092c5d1120d03f62e8892481e7174449940eb8bf603ac4aa853c81cf181c371976b09fa027c4b240b1836a0f1c1e5800301ce267c41887270e4a1d6cba785c5036a0f1c1e5800325061e2c0e98631000203cc5eb8bc516922ee439b852f042e182c83980fd237202c411b812515d103f644e88a32502017c07e8ae881e7074c31881b5078e0f2c001928301e614bc111861102d504968e796231e7503ce0e981b5078e07d2073c1b5078e0f2c001928301ce2fa407985b917a903ce37781d3036a0f1c1e58003031617145e540e7836a0f1c1e58003250606240f280f30b7217140aa812517ae039c0b2412583a61cd40da83c70796000c941878b02f604944018a2e81e703cc0f2c1d3036a0f1c1e5800325061af42dc85c517ae05ec5e640f3836a0f1c1e58003035203cc30285fb036a0f1c1e5800325061e2c0e98631000206242dc81e52a2e18940b190b51d5503ce0da83c70796000c0d4878b1972074c9418631000206242dc88310b8a03cc39381e502c6079c753852f03eb05ec5db41e7a57a1ae491d8e831d56580483941e597ae2ee45e286ef0ed9074e0da83c70796000c2e580da8377))) (q (q (ReplayFast.packedGroup 6 0x4964a7b88b91186087c22187050662042a05bc0b70cd6425a0b5c06707fe28ea0b3c2a326e105961bc911882c3183408c8a2303b649ca0adc04d00450556626828317690516058831881d7005456d409784ae031c3728d8f012e06b407541358162002a098c0b100d103b637080db16a20004058806702624dec1fc8bb326e246cc235859f05224ee477480ed05f104c60588067000219943708b510e6623a443f88a323664dc4a51844b050225fc03d846b1dd22f345e082d90ade522c8dc811501da04845ef823725b22bc2092c05b024a02c42e88ab2824b049402d8bd6824b030400083c9182d03b618a80f50fea1a2a008c01101d901160088044821700448f1410580221e4a068cd310362008a066d6f10181030e39a8984815f02c40aa40aba19e06549bb96f2813702c4551405f80be3e52040d36f26e101de1e38c1a80bf09d40c183c7147d017655183c7180d012656e84cc8017002c03b8022807b0c8c2978c50807702c4011403387fa09e2011c05b00ce017401f8023050200f40198f4110363e2c040403380460a0401e8a4700b6019c02e803f00762b1c39c8049153e267c52e8033010e2b0c02f82b710e20b74325917c81030fdc13c40498092208c02e803f00b6019c1fb93948093016c01e804900762b1c23a80230502019c02e803f07ee02ac0908b292669008e01d8ac70c12020401d8ac70cca4f1c01e803b158e016c01989170045020601d899f158d00f601d8ac70cca020454f93c700b6019c02e803f07ee00ec5638081153e08bc4fe8ac3042a041401e40818136016c033873900762b1c02e803f07ee4dc43cc8f8b053a000454188cf1066133c7818080813717ec55e803b158e27f4561805d007e016c03383f70e7200041868a8280bb00ec56386e100022a0c39e805b00ce1ce402e878d2bee45ec92e8a470bfa2af41ff8aab1e820bc202ec05b00ce2b0c04d8a47060a203c437805b00ce291c1ff803b158e017454f82a926e22974019828129be1934185409b80ba5c84561803b158e016c0338739271229741fe95af1f164dc414082a30156048442495b920f5020602d806714ba0ff4140859d024202aa02ec00115061d4401d8ac7051a2b0c1a98a5d00b6019c1fe809b007b016c033873911d2224c45288f900762b1c3708665157a56e415e93f71556201c060403b80b6019c01d8a9f007a0ff41ff83f714ba291c0c280a30c0e30c48448c01083610740409336807b016c033803d00ba057441180c280bb016c33a81730502019c1ac933b007e017401e8a470e725bd4057405d807a291c01d8a9f0dc619d402d80670dda07747e8866b157a1b6416e805d02e60ba4866803e80bb0574411805b0186019a01ec03b153e1b8c33a805b00ce0574b4e937d1026208c47c8f91007a2aac066866b01a229740b980ab0242041402e86ed0db2042c16e8ac3187e0c2a082c751015d017601d8a9f2d3a23e402d805d00ce1ce4a7b87830c1610148e895b90fc22b0a066c01100b6019c39c969d11f2230c45b8675127a030406681dd279619643a686290d424fdc08283250e090176008803b153e5a7447c937d1f2200f4555805b00ce1ce43cc88b70cea151409280c1019a07742cb9113279619643a68deb0d420a1c2278dd106ce0172092c03b153e5a7447c937d1f2200f4555805b00ce1ce437187212bee2b0c395810b0dda3a2455a91ad0ab22a0c55e87510579042e3718fd10dae04c455e403d8dc6016c03387390e7e57dc5618c61157a56e49fb80c1007a15142a88f43156a12bc5728e88807b1b8c39f95f715863184adc93f7018219ac55e942f007a1bb499f86d7055e12bc54185dd028e5a340d98185080a27d201ed3f70182016c033873929ee3a243a88ab502162a0a01dc05b00ce00f43728a5d07fa19d40b987390076291c4768f8b018702ac0348f40807700ec02d8675007a1b940b9806714ba0ff406185bf155500ee02d8067007a1b9452e83fd0cea05cc3bd8773099e2b0cb90803b1556030e22886408077076402d80670e7241ec30595b90b3200ec01f403d802219d402d8067127a030c1fe83ff07ee2974523818505d230c4af9828101fa030409a8405007a011456140fd85d219ac0ca80bb2bf9030e05780110cea016c0338739127a5a7446188f901fa19ac06080cd03ba4fdc9e58629020a030a07ed69d11f2057441e80fd007e07840b740fd80b619d407e828128d605ca07ec05b00ce1ce40ae88230ea2165c05580c101ca03f409286ed29ee53e430595b9156a219c2d68f40824b016c03387390db24654aa282dd14ba2ad415286fd29f103f602d8067030201a455540ef8cd605d206bc7370edd02be0008a828107035c0de889d235502068368157014659aa03fc4f12daa082408780dc80fb1b8c25e8e0b0dad0046008800100a603bc03f937100b6261c008873300fa0204140829d26fe25c203fc0110792000402980ef015e01fc041805b133a46cc4bf844b27ce2652057c011015e03f4a0981e881fb00440ad80fd0002014c3998081028a15643af8125017a4dc4331828105463d84232816112e226d415b81d5129905861e48010824b049400841458022056c0008053024a03f402d873d028a1b84365414583da4dc414882a31bca02f403f807d282204342cf89f91c7e073420983f5028a) (ReplayFast.packedGroup 6 0x10e48d9401380263ea464f401380aa310c0258773004a004c405805d071a01a4031806f1712022c042809f004a284c6199353033e314c5f0408b804a012c3b98069071a181c27d84c10da6284c89b867b230a00ea037c0a325fe422407d81bf0841018e99f802500aa310c025877300ba01a41c68063186600049a9867b284501a629a81f280c70154621804b0ee600947a6805d88da004c455844b2266030402a8c4308ba0094619800d1082284a02ac02500aa2e2402e8001016208d4011405d8172009202ad1a1002723e402a80c50026310c3718009004a19acafb8c9b00ba32248c1954502fe308202ece891d1a1bb44ad8c208027015406280250c0e19ac006884114263bec0df809102ca01c4009872f02a10156461802500ba310c02a80630dd634dc97f82810a561c0c02f82e512d604842f08be107ee06ba031c05d188623e40348c4317120fe439a82dd0002308487483dc80ab0174621844b01160b7402a8b8900c6016c5f0406387f24bec454800110660f74610405581160b74461806f00ba310c01281030daa0b9c03186ef018201541ac916680ab009408184c10146112c303828100aa39bc34088a91066023c6108369080e43ac1f28be1036604e4103408f80121d845838111023a081a031c05d188623e4031408b80ba310c47c80698dc6017c031c16f01150176461802500ba01a40478085013e028c2758b8900c6067c88d89f9138a13a2031c44b004a0b7417788b317c247b422e8062811f01a4037804b0ee600943039269011e4a5405282ed01220362052c04b0ee60094034806f252a49a404784c108da44da047c04b0ee60094064808f05de19cc1bc949f1d81023e7c4825703864b1499b406f889614ac2718703106e1bb400380c080d3012c3b980250c0e34dc5c4806905de0bb403786ed0dde4cfc060800d000e023c273805b17c20ff40488e832a4e4cdc090840c81230934a0c408f80961dcc01282eb1f6a284c009406f80961dcc01287030a560bac7da976b013e130425e827c80d3012c3b98025033e017c381852b05d63ed4bb5809f097a44da02fc6ed0dde033202ec04b0ee60094461860700ba007c00e8b1f12aa027c3d980550a5605a40df84fb0e063a0c37686ef05da033202ec04b0ee6009447c88c30cea0174091819f186627e420283f52796070c0608d970dda1e0c3a89487184101760258773004a028c1749089033e0d2c4fc8705205e1bb448a404b80123be40124035816229ea012c00100b600d4025802500de01a2012c04b006a016c5f0805d193e2ccc63b80251b8a04bc61083610f320f1c7c58023071e0a0414192d717110176025803500b600ec01a804b00be317402e8b8900b62f84610836116663714012808f0f3204dc7c589d318ed01de37796f480bf012c01a805d17122ccc02d8be11b8a009402f8c9b18420f1c011852f06c21e6494c8f8b089601dc0348c7680ef04bc1c7828100f6551c052814a80bf00d4025805b00de1734011405d934e0b52025c04b133e0172025c05b006a371402e805b23664dc4370866508d61184140819905ba012c1e48aeb16960adc5dd405d869e016caea405788a24c5459a40358b8a172c2e885b9006a017402d805f10621d0c02b807381622ab202bc5470ad621dc44180570c2224ec2c283a300f1015e03a8057156d00d602d803515d5015e094807680972bf45ad82b717fd009602d802507fe2574025899f17b9012e01283ff053e2f8401ac5d10b8a172c2dc8067178e036c0948bd0804b2574575803516660524597802525062cc2012c78b070e009201ac00115fa0f245754009809600d416c8009006a1dc4059826d00024faa004c073196600d402b971101c201cc68b86ff1a421ab468384ad0d1a1d0405890790f461e9442b87af28da2324688842d00125c1c0488cc681c301cc01a8cf880e700d43b882c300e605b42498fc11da65c92039c057006a01cc6558cf5095a33c428180e90d1a1d0405890a720f210b400484350f4a33cc3d79707197e024601a873d0e7e1d0415f82db14825d9417984cf012101ce3468057006a1cf439f874101c25c4437e87011a321ab468084ad057e0b6c52080b105e601cc3d187a510ae1ebca368d0b08725c1cbb288bf1981038602b87011959031635e80c480af015c059c03505b5015e3b8803508561094112810100ae0004059826d068a0b1ca40851701b102ce01a82d880af00d43b888f0809701ec0b640358e761d0409a835d06b20d5c03d87790eee00042e6804b01aa00d402b80151332148c28f8fdb095a4014059405782e6000403d835d0b9a012c01a835906ae015a059c73d0e8229040a5405781aa00042e6807b0e7a1c7c38e87230e7e1c8402b812d243e12ec2628f210a2a12b48029765058e558202bc73b00021cf43a08d1d0166015c16b8cef02be061c66b83a500b2038461383fd0376030202bc71f0eee06e201ac0d502e61de438f871d0e421a3424986b729020b2407d852701fe17ac0968cb11a0a33b468a80351a1d012e1ae835906ae06240b987790ee21c84851820b049e109c0d3911f045606c42f6812d19d232c4670805721fe07640258cc4825b1cf439d812c82e716ec0b6c74101621cf439d8177004504f620281b320a504a6094813c8107183c041410b8dde1d343cc92512d3a)) (q (ReplayFast.packedGroup 6 0xc8c0ce85bb1809006e0008767026a267c00a87330b9a46cc7d4844b00360ffc9c5401b9682036c89e8b96802b000400a801b028a0ad458085cd00ea267c57088c50e66000415a8b0111d221c4452874520ae46cc36090af1f52112c581860b0c1e184457b88bd002630a457d401b8002005415a80c30ece049c2e685c718164f0c00d80b1019a01641fe80111b4d033600082b5024e171c605807b04aa0d64211840518b2369a061c767019a04d200dc0b100020ad40708ba0802b02c415a874b0792019c06182550b9a036c06f85c70a5e03a44d180530c6603ccb4f90af080a101c43c888d064e108c5d885db002a006c00940f38c2228e2074c0b101c3033403340df81620f2403385cd0b8e0f243a580db01be02c40338001056a01ec0668bbf00a6181c2dd8bd504ba184409088ef215d037e1e480db0162019c12a874b00020ad40668bbf00a608d43038b4f0ed6415c46c8b6b10f2223448291f100250336000807b04aa4dc44cf86e10546167c099961b272d030e1e482b515de267c058806700f61d2c4bf91b315ce112c2e680410b762ba405cc54718b2184497b83a30ab61ad2007c1bf0386028c375928d035a003a044cb17011102de17385e2814b17ac009408b976e2b9c08a8b4680a7016c5e54049a072004a001c0a5000600c61bf80c2800702941bf803b0b76324c6528003189a02941fb8739130a06da001c04902b6016c2e680130006014c2d88c810a9209543ff8c2b0ea2329486280b709a2022c17486e51862017c4aa8781006223e425793ee811743145f5942b0ea2022a05bd0c50026000c02985b11902152412a8beb28561ffc61587510eea3c7c045c0cd1721014e00187ff1856004c59e85cd0b5a4314640854900062fac1ff836128561d4479f94f70cae1bb437795450181000e64980030a8e014c64040038172000c009804980b60122001c003167a324c30b808b172210043a788cf1e8653dc8188f91095e1bb4202974703660fcc1f882dd0e5a1b5c3718c6326f20bda001c0011856022c5c88c930e9e000c0098fbf0a9602dc56385cf04aa50ac5f585cd019b0d841fe8013194a530c7a194f71e7e101425786ed0cae53b436b40b980a6211a045c05b17d650ac649800118560d840248fbf01164b2c5b48b3d1902498487d8ac68117004c37282e90e9e329404586ed0db612bc8ca86570639022e2a58e89241e23e40d9888d1b960c4a024c03b00062cf45f583ff2856171c640812f11d221fc2dd850e8007016c0db808b0092000c4828c4d285632945c8839b0171022e3c6805b0116000c061c5cd0075000e02485fb194a000c62681c703aa059402d803b04aa348c3da802e8093030c02d80488187030c01d80010469030e25f829280932faca158c630076030c02480b31899012612a92cb194a17ec1fb938f119e21bc41983590846438c2028f07009206cc0428b870be1030e9658ca518c614bc2ac8c93016631341fb82aa80072e4400080b90e72211c2e38003158d02e66158751080e18c41fc83d5295e06944c29031036617ecb2c8c92816f062402d803a8167071c2fd82e907e6037c68d8a12814b016c5f5409f8dd601a62ff8068805b04ac016400980122c1a04dc00909ed02460048b3a811f0024afb408b801207ea044c0091bd10206004913880e700242f4406f80120442034c00922f5018e004873080ab016c098403b82ee00ea029c05b0b8e00ea027cb01184630540798ba080970a3c009403da8960c9a01ac7c7009d009637789588027004c2dc8013004a00d42e292ed035617442e5804b007a304402d83c717a100f6025805301ca062c01e813e80a7004c37680530dde064c64c40538e9e004c30880531112221c47f889f023e1e12029c61100a61bbc60f8f9d18e9014e37681930025012e0098ab7155a2a5c2978223027e2aec3768192806b004c2e5805b0026174401a80b100cd00d600985d1000200d400985c50ba2012c03980530162565a029c75100a60c8c55b81630211014e009878b01361fc4029803f07ee030a029c0090fe2151c0128ef9152e114401194910c8610141fe86ed2d462952025c0130ba2013455c4049840a597418d4023a09a240ca2740138026000402d80b1009229ec0128053183a267c0b380230dc20954025404980b60f2401280b100ce0954000805317ba01249b882a30dc2012e7d4859f009613440449229032d01264cf80238cca4dc4ba7818f23660a441564013801200940098055193e1cd402d8063000202c49658c2106b2008c12a842321c610143a880692062494463486ed0dde03043af80b722be40cc02440698002308402d80630162008c012825506b2108c5f08055193e0fdc1c38c43231e02dc060406380b62f8402a8c9f17120ff439a879910f6016c02a8c9f002631740128001026a050c63b944f0b76322202ed44f12063a3202ac99f004a27f45c4805518860fe40098c5d1936017441f937110de0c1c257817d1179017601287371b8a0a5c63b40558012199437080250026317402582ef00aa043494e92bf08e627844ec8c770e8e10141f58c8900ba068c3008c9b0a5e32ea02ecc890e9e1cdc16e8b8917c20ff494d80812062008c1a590e118d10156009804b05de2e2401280c10dde1d3402d8dc517c20ff408d91b28097199437090f50332) (ReplayFast.packedGroup 6 0x71c009404f8abe004a025c561002501162fd80128083156400940258e9a009201ac2f300c900a6338815080131b944cf942b0082233c4198029001200d40888045001200a401a804a8013013c05c8041133e50ac45288f9005201b43e380b71c3e2c5c0888de52dea4744086860b00124fdc060404f805202cc08886e5133e50ac02088cf1066013c022c05f05ba0112027c0290166012e0888041133e50ac45288f900c500a6020899f2856233c41986e50052017c16e82e9022201161ee804e8053004c020899f285600a42d68829025900a60098041133e50ac00181090a92229404080288083267c0018041002601140b992cb01b6183c02581230a5e3de406086e500ba12bc8af86ed0096048c02281732596036c29780410026183c4cf8003027e24dc096889d0b5a21e4084816d265d017609180db0a5e004c02e85ad021205b489391891179017606d801329fe04b2025c0450082004c0b9809f01b60154041810880830174091809109861f1c02081732596091c025872f2c0e053a048c05d0246267c00180c109861f1c0b9914f22d6040a036c6ed0dde3f44060405d933e000c267806d006a04440b985fb2596036c04886ed2de6391c37282e522be132c2648097088a0364096824d03821ed41018de5005e0024086813b00ba042204bc4c9259617ec8969341012d024696580db0a5e133c4cf8003012204240b6813f025a16ec077860b235a1792077c937113a226c43c975a812316b409f812c80db048c4cf8003018201140b992cb01b614bc7bc88370c2205b42d6812c805323e4036401f82220fe44678f911e5e1b8c00f80130c1e3a2c14480b8803f04441fc82f3003e030440a93f7072604b200fc4c30cd603bc7e881410dda007c014827b1d12024409640fd8a5e048a040c6e505d2011402f969d26fa23e47c88073095e177c0d9902f07e60dcc2029531021901ce0c889290cd610149e580c0808b1b94174804500be0004086875100e6004c1ac80bf11ea19ac37b86f5032212bc04088f90f021e0c30784050852036a05fc35926760a0417488eb000603049a78152808b1b9417482f302b64e2400192cb2be630c406d80fd050201140604081911a01cc0099437025a02042d6810927da4b2c06d4081911a21ac039801305d202e404080db237a06cc0f1902f07e60e448be872d0826048c84b91f701b102064468073002650dc2d9812c80e71f1c01a40499d121e04096860b0c1e0122036c11100c705bc027c001021900d602785a50dca02cc8aa933b01ea1a941748035212e595c06c81cb288a06041f94035869600d400182e90dca1cb4335918b01820314202831109921b6c37680be809f0ba40598073293a013c396919b09d1013e37280b300e60004a4e8553006a0ba48ca8191212e013c2659137011a01b44fc80c7034203dc8aa83f500c602040e6818724020342039c1930dca00d417491950322132cbb2804f250a023404981a101ee45544fc80730d5212b20c9c2e90e5a19c41fa81cd1ea9013e1749097009d063e140828326e2000a031c5590ebe018a0c6d15f0181062e070838e830b040420380de81c30d8c1b080e08307048c14181268303447c0684015802a5c0a001c0150005017e00a805e8033005400c4155802a05520bfc0152c51034600a80d080cb0054032417d802a072201cc015007105ee00a8320818300540604177802a11520bac015039d05ce00a862e82db0054b8a4169802a3d020b3c0150319058e00a95d682bf0054a5b415b802a26aa0acc01513a1051600a83d0827300546374137802a3062099c015188104c600a8c8e825b00545ec412b802a315a094c0151805049e00a8b70824700545e1411f802a317a08ec0151631046e00a8b38822b005456f4111802a2ed2086c0151749042600a8bce8203005460740ff802a2dea07dc015171903ce00a8c2681db005461a40e9802a2db2070c01517f1037e00a8c3c819f00545b040cd802a2c42064c0151709030e00a8b5281730054579408b802a2caa044c015160901d600a8b2280cf00540ad4059abea004a01ec5530025007603d8255036216ec9cb825d003a00f2029c6e313fe3194619404f86b6363c50981cb07e5012e33580b70111010633580c901a60b94067401b8fba004a00ac05b0162006c1e480670082005487d80da802b01044cf80150082012c00d83c903b20ad45df852f009e2f5465d819d29ea10145f88dcc809f02c400d83c90b76019a020c01503b2006c1e480b100ce0ad402091050b9a036c0ce8a388083006c1e480b100ce013c2e68040809f00540ec804b086202c400d83c900ce01ec027863101da198c140874b0e6625fc37091b30896022c2dd80b9177244f45a4404f80361d2c360876b00360f2400a804b03b2237c3cf86c10dde375c2d187d080973ea4025801b079202c403385cd01b61d2c00a81d9056a1ccc5a791052502415c07990ae8097006c1e480b100ce173406d80550e9600540ec82b50e66267c029804b2e2e30bc2dd80f300262f5485781df1149012e00d83c90162019c2e680db00aa0ad44cf80530dd61d2c00a81d90ed6013c617866b0095013e15a8be9196e50340ac8bb08037005415a80010036049c0ec80590b76013a02cc01b0b9a049a00dc97f00021d9c09a899f002a076400d88030b9a)))) (q (q (ReplayFast.packedGroup 6 0x1d4403e804724a1023e39c80d705a2494441e886f0dda1bbc87580c105ba19ac4c986df000612bc228893f29b501f63a888cf24a220cc37683dd05ba4362037c98500210196080830d0645006e305860f0035018e09580531445008617483ef06f20decb5189290a420fcc031806f00ca008405089648043029c01091a280df0ba41f7837b2d4624a429083f30dca0654abb864f01024a12031c2e907de0dec1f98929018e024cabb806313f101b602e801280d30dfc0ba80f910fe16b40c780198e721e647c5838f009a0d841b2836702b2040400c81450252517c4158453089a0412030d371050209ca029c12b025e0472024c0c1000600f4a15883f0f3e031479b8060807b05dc0028174803f030c1ea873500d2036c02a801f021100ce1ee816f05ba017a006c0050dc20032017c83f26e221bc14094df0c9a0ada014c0cd025e037a012c0fd01b500360478055000a00940e1859e800b00dc01e8049005e0ff401986070dc600a4002815f0366046402a800c8067014c001803d005e0ff402480010e6a00cc0948f13026d00ce001803d005e0a0c1fe800f000200ca029c037001e00040798003007a00bc14183fd006700cc1b083c7071e002c090801c8067000c01e83fd10460572017c03700a600bca8c80da805f0124017805b025900be01780530066003c000806d0a96183402d810d01fa2262019c00f006501b60a1800a80a700bc02480370006014c096816d0212048c97b8879113a1ec406d402f806e015401740538b9e019a024c05b0b7600ea017c6e3005d011e37780c0807b00dc024852b001e011c01e805501fe000406780fb02ce181c029813d0009012600780fb007a011c307805501fe01240938607000a06cc45395388093003c023803d00aa03fc07d80490006012e3079565042e112c06c4049801e03ec01e860f00aa03fc2289564808f00f400780fb0c1e003c02a803d0dc6049c0b386e1000603fc228956501f500f602a800f01fe03ec01486e30dc2049c0b3800308a200f4064944f20ee21e4257889d2a96024201ec00f00521b84001805501fe1b8c0938451008a059c02e8001019e010400980830c1612bc36684d907e627cc434403380ba00f4114860500ba011c0b2916f2a6d003601980c1011e0032019c74d011e00ca006c66b001a00a4191860f001e03fc39c83fd119e3cbc02484af0dae1bb43c087872b3a1d4420281b325b60402024c00f01fe00a407c8893064646f40d9802480670c8c014860f001e03fc377805b001a4f341fe94f6804b003c000802f001a016c9e68029000a1dd4019802501fe04ac08083fd0c1e1d4440f8a1d298500960198775005e003c000800d00b64f34014854900920ff40b380cf0c1e00b43a8800b04aa2b6c7e08327069610145098959004a3e9437680c111f2223402540498052000447488cf10fe224c79795490016095419384050091012e8af90cb095e1d7c0af85d88093183c9f6817918e212bc12d40338eea003c000800d00b64f3401480fb064603cc1fe854900661d441e388cf1ba2002c797865704aa3f04193840514264944a1a93cb01aa1bb4098944d018100be30380050366003402d93cd001e00a4000802f01f603cc19180f907fa1d441b0854911261e6408c83c71176177c0af800b0cae12bc33d86dd05de10640b8402f8052183c00780010366003402d93cd005e040407f875101f20ff444994f7237a1bb437784af031900be014860f001e00040df81b32496223c449887b11fe03e4aa493f7019e002c060905304aa205c202919c801b016c014810901b600343078607000a06cc0df924b112623fc9fb80c11082205a014c05d0095003602d81090a92036c30781230a5e00040868751042e24dca9f80c1113612bc3358f2f0dae1bb40244005a8e2003c0b28005019600ac10187b5254201b400687ab00ce00a40b8400d801a1d9409f84e9005e026c21d807c805709540334005a8e2003c037804b013a081410187b5024202cc2578e0d000a031c04c80f1013e468c015807102be061c8e0833f0016050c2e793cd02c603fc08483fd1e8501c602685bb001500160b28005015201c41bd80e6816701bc04e82030f6a08140b2804b017603dc07a80f101d604ec0a687ab022602cc21d8441095904ee037925507ce1ed409d813f89a2019a09dc09b09d2211436b86ab05b103ae037809d040a1ed405d80f5084502ee00780a900e201b6397802913f1012e047804500de012c03680910106149c311406f85da0fd41f9872d2e45012e022804702ca02ec10187b51a4e27e401783f500b2012c1b5922101061b542c9806e8177094c033409d849a0dda023c04f00c6020a007c00f05d240bc1f9872d0175003e1ac800f0dca0ba40239089013a02ec6e18422801f0d6400740d9a53a0302048c05d008a0242056c0ad197202a206ac0d5019607aa030c1270306048c1fe800100c20d84094408780b6021c06c85cb0b9a05a2068c0410149021e2d98001024259e43c6860104b2021c32a92cb011e13bc021820323e6172c06840878f1a03ac0434103a5ae002a06cc5c3010d01a63718068816f1bb437780c10102001a059c5d50ac5027e2ea862a812f17540eb40138bda004a048c5ef0025020e2f880128103130c009406d8992004a032c1cb0025018e265801280bb) (q (ReplayFast.packedGroup 5 0x14c010852f248a4222008c00b0e721dbc411801100330d841c7828128d5004639c879910f6233c7c888a511f2002c000810100e60d64257933b27da004200ac0050e721e6443d88a511f2002c00082e90dca577c02f8e8929ee04e4045860f025e51ac008c2810031002e00380050e720dfc0ba8071232e002a003c18f002a01c41fe8037000a1ce4008832300ea04e407c88ed114a224c7c588f9145e3a2406086ed290e19ac0808361071e008c00384af1e520202011c005060a21bc40783fd06fe00d4031917d25720c2a008c00500e2008c0458547006e046c1fe873901f22294035888911f21d3c308836f0021008e1fe8739025e03e4476887f1f164eaa00ac3fd002a0076007800500521ce43cc8f8b0002062a00ac00f006e02d400280cd07fa1ce41bf8155002a00bc0764015801e0dfc86d8154801f019c2e683f7000a1ce40078001119e20cc45288f90646046c0798751080e01dc0b783dd008e030437682dd023e5bcc04780fa802700140438014801f019c007873907ee233c41988a511f218c41ea80230002061403281011e0e01040a381b30c1600743bd8012804700040028023004e045400783f70e7202243a8830d080e01a4047804700a5009e1b18001025e3ecc0078023000a1ce41fb88a511f20f541bf806902f6033c030804702de066c024400f80460624002873907ee1dbc41188e910fe0d8c005800f00de022c097838f05060184001402383121ce41fb8005119e20cc45288f90b76003c037808b000204dc03b816f00fa0f72007c075004e04e2005c00506fe03fc0be89f70191001600292cb001e00ac05a80df001608bc37480bd0062030402582170c1601647a3400b800a003c01580df259602d41ac8003006603b4018802d0016095421190a1080a008c09984510076182c01e860f095e034201ec4510e7222f4947886d115a21ec19c403b8c6a041cb4f402d80060014007802b01be00cc0768451259600c405a802d25f2011443e887910de227426c8937095e182c068817e80670014007837f00760d648b3829b0dd6028c0d6860704aa08d48c98423223a514c0878f55012e2594027933f0b160292015c739000a0fdc4cf876f10460d641bf802b0502206c09080010076095403d85bb21420972015c00506b21ce41fb88cf1066434c16e90eb080a00ac211401d80660402002c005003a0a049b84031816a14bc076401d8e720dfc00681770ede208c00e837f026900161bf803100760dfc01e800302ba208c002801d80020384a47801c806300c40028003050603a407f837f007a1ce407d804d001601bc2dd80c880fb0b7458680c0808f) (ReplayFast.packedGroup 4 0x66001878b248d002e001878b08560d64001878b084e00641f581c300aa08ac02d85d125060054215833b04ee006c3bd82df1062428c392801d0dbe09fc29284ad01ba002a00ec0030ef617442dc805b1e42145426384ad2402002a00dc0031d821c94418401980061e2c213842b0676000c3ae904a802b06a4001401380b6015405880e500123bfc1e940118006016c057400f80b60154ac7400d8f160d64923811722fd002e104807f062d002630b860f155d001e864838e800b001407140038006171c033400581a63eaa001c05b000e000c002800d02e90016001805b00e200dc002812d0e9e04249e680db001a229430882ab017223e43c0802502c202da001c00500b60424038812d0a8e001c08881770012000c00f949102450026003805b02ee001408893cd00021b840868751080e233c9288833153a017a003c00500b60022002c007001e002c0748037016a0014066802906fe05cc39c801d0ede0a043f38ebd010a07c411e8102801700441c4800b07fe0d6400586e5000a0ba402f800101121d4403a808d26760084140840508261e0c47c88ab10f20aa405f80030156015c8fb811c8023002c00080370e721dbc4118011002600640794011800a1ce445288c30016000400a82e90dca004401c805f0ea253dc928801b080a))) (q (q (ReplayFast.packedGroup 3 0x20c403c87270e52003c4d48405000a234c50f400f8c16183c022806c80171d343a78124800b00141d7804500ba0fc439780828013000c0038255046e004439c805b10624a0c3ad80b101ca01e401f83f72892004401f83f7024a1ce445283c711f24b8401f4007800600543c5842b250600643ae800700860c5414c80ac800f000c2dc85cb0032002c00a878b19724a8402283af254620c43a187250ba21d7485a80552506109c215833b06961014008805b0402048400782c70162039403c800906c2006c0a5828100a21a0c225849f00261bb400b82dd000e293c0778a50800f0ff4003401b8e720b3c73383872985) (ReplayFast.packedGroup 2 0x1c9402d805502ae0524ba78a53012a42cc54a400b800600242e88007000a016c02a878b00161ee4512400b80221ce45174009800617442dc8055006e001c00280110e72016c191804d02d62aa45178aa0800f4a0c0014005800a001c12a80e4800b000c2dc928300160024976800704aa419c12c8257046e)) (q (ReplayFast.packedGroup 1 0x1c002800c8013000c00485d10b72001c00280110e72002c0928a3d124e04bc0078ab10d7a0714085400f8006004400485d10b72001451e812f1062) (ReplayFast.packedGroup 0 0x2d80b1000600042e8800500b61f3400480e48003000c2e88001006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44008 : (runProg 6 (evenMask 217) (s44008,get4 s44008 0) p44008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h84 h94 h96 h100 h108 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s44008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z699 u94 94),Z4595,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1520 62),Z5459,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2390 126),Z6941,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3715,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z864,Z4808,Z864,Z864⟩,⟨(R Z1787 u36 36),Z5777,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2586 u54 54),Z7257,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z369 71),Z3886,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,Z4960,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6634,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2897 56),(R Z7632 u116 116),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z541,Z4246,Z541,Z541⟩,⟨(R u28 Z1289 28),Z5279,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2207,Z6790,Z2207,Z2207⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z733 71),Z4667,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1652 96),Z5486,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2438,Z7042,Z2438,Z2438⟩⟩,⟨⟨Z292,Z3761,Z292,Z292⟩,⟨(R u84 Z905 84),Z4859,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5830,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2635,Z7278,Z2635,Z2635⟩⟩,⟨⟨Z440,Z4007,Z440,Z440⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z6710 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),(R Z7832 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4287,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u28 Z1346 28),Z5321,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z6858,Z2232,Z2232⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3606,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z776,Z4744,Z776,Z776⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z7170 u116 116),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z316 7),Z3826,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z948 84),Z4884,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1903 117),Z6082,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2671 56),(R Z7375 u116 116),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,⟨(R u71 Z1169 71),Z5193,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2074 100),Z6747,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z629,Z4335,Z629,Z629⟩,⟨(R Z1390 u92 92),Z5368,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2280 108),Z6886,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z804 96),Z4785,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1741 100),Z5738,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2522 57),Z7201,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1049 u53 53),Z4937,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6282,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7482,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z500,Z4102,Z500,Z500⟩,⟨(R u57 Z1239 57),Z5220,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6766,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z658,Z4414,Z658,Z658⟩,⟨(R Z1471 u61 61),Z5395,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2321 u61 61),Z6906,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z704 u94 94),Z4614,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u63 Z1571 63),Z5466,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2396,(R Z6957 u116 116),Z2396,Z2396⟩⟩,⟨⟨Z264,Z3722,Z264,Z264⟩,⟨(R Z885 u20 20),Z4818,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z5794,Z1791,Z1791⟩,⟨Z2611,Z7262,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z389 1),Z3981,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1100 u54 54),Z4969,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1990 7),Z6653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z7685 u116 116),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z546,Z4257,Z546,Z546⟩,⟨(R u28 Z1300 28),Z5290,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2214 u44 44),Z6809,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z742 71),Z4687,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5494,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2450 u127 127),Z7052,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),Z3775,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z909,Z4863,Z909,Z909⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5855,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2656,Z7286,Z2656,Z2656⟩⟩,⟨⟨Z453,Z4014,Z453,Z453⟩,⟨(R u7 Z1139 7),Z5024,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2024,Z6725,Z2024,Z2024⟩,(R u121 Z2957 121)⟩,⟨⟨Z583,Z4295,Z583,Z583⟩,⟨Z1355,Z5330,Z1355,Z1355⟩,⟨Z2241,(R Z6867 u116 116),Z2241,Z2241⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z784 u32 32),Z4768,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨Z2489,Z7181,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),Z4896,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1911 117),Z6110,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),Z7454,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z482,Z4059,Z482,Z482⟩,⟨(R u71 Z1175 71),Z5199,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6751,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3021 57)⟩,⟨⟨Z638,Z4346,Z638,Z638⟩,⟨(R u28 Z1398 28),Z5375,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u108 Z2284 108),Z6890,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R u1 Z823 1),Z4791,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),Z5754,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2542 121),(R Z7213 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u117 Z1058 117),Z4943,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1956,Z6338,Z1956,Z1956⟩,⟨(R u126 Z2816 126),(R Z7520 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z517,Z4189,Z517,Z517⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6772,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u28 Z3080 28)⟩,⟨⟨(R Z674 u46 46),Z4546,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1485,Z5403,Z1485,Z1485⟩,⟨Z2339,Z6911,Z2339,Z2339⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3533,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1581 96),Z5473,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u63 Z2407 63),(R Z7007 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨(R u84 Z894 84),Z4824,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1796 100),Z5802,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2619,Z7267,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z421 65),Z3986,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1105,Z4977,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z6666 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R Z7730 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z551,Z4273,Z551,Z551⟩,⟨Z1322,Z5301,Z1322,Z1322⟩,⟨(R u108 Z2220 108),(R Z6816 u116 116),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3586,Z35,Z35⟩,⟨(R u71 Z749 71),Z4734,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5533,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z7093 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z304 7),Z3782,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z935,Z4870,Z935,Z935⟩,⟨Z1893,Z6018,Z1893,Z1893⟩,⟨(R Z2660 u116 116),Z7298,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z461,Z4022,Z461,Z461⟩,⟨(R u7 Z1146 7),Z5031,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2050 56),Z6733,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z593 u92 92),Z4315,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1379,Z5334,Z1379,Z1379⟩,⟨(R u108 Z2272 108),Z6873,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z794 96),Z4774,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1729,Z5709,Z1729,Z1729⟩,⟨(R u108 Z2498 108),Z7189,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z329 71),Z3835,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z4926,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1925,(R Z6162 u116 116),Z1925,Z1925⟩,⟨(R u117 Z2758 117),Z7460,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z486,Z4067,Z486,Z486⟩,⟨(R (R Z1203 u20 20) u32 32),Z5203,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2112 121),Z6757,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z647 u69 69),Z4361,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5382,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6895,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3677,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z845 65),Z4797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1753 100),Z5761,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7225 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1070 u69 69),Z4947,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1969,Z6506,Z1969,Z1969⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7576 u116 116),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨Z523,Z4195,Z523,Z523⟩,⟨(R u121 Z1271 121),Z5266,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2166 108),Z6779,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z678 u46 46),Z4566,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5421,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6920,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),Z4651,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z5479,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2423,Z7038,Z2423,Z2423⟩⟩,⟨⟨Z288,Z3756,Z288,Z288⟩,⟨(R u84 Z901 84),Z4852,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1808,Z5818,Z1808,Z1808⟩,⟨Z2625,Z7273,Z2625,Z2625⟩⟩,⟨⟨(R u65 Z428 65),Z3991,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1124 u94 94),Z5010,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),Z6686,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),(R Z7794 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4278,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5317,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u108 Z2224 108),Z6849,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z762,Z4740,Z762,Z762⟩,⟨(R u65 Z1692 65),Z5544,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7145,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3787,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z942 u20 20),Z4877,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1898,Z6038,Z1898,Z1898⟩,⟨(R Z2664 u116 116),Z7304,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),Z6739,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z621,Z4330,Z621,Z621⟩,⟨Z1386,Z5364,Z1386,Z1386⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6882,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z800 96),Z4778,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1735 u36 36),Z5717,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z7196,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3859,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4930,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6225 u116 116),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7474,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z490,Z4086,Z490,Z490⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5213,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u121 Z2121 121),(R Z6762 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z652,Z4382,Z652,Z652⟩,⟨Z1459,Z5388,Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),Z6900,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3445⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3708,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z853 65),Z4804,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5768,Z1757,Z1757⟩,⟨Z2576,Z7241,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z365 71),Z3882,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z4956,Z1079,Z1079⟩,⟨Z1974,(R Z6526 u116 116),Z1974,Z1974⟩,⟨(R (R Z2876 u120 120) u127 127),Z7615,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z532,Z4223,Z532,Z532⟩,⟨(R u121 Z1279 121),Z5272,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6785,Z2187,Z2187⟩,(R u126 Z3205 126)⟩,⟨⟨Z689,Z4582,Z689,Z689⟩,⟨(R u62 Z1509 62),Z5429,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2382 126),Z6931,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z701 u94 94),Z4598,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1521 u32 32),Z5462,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u126 Z2391 126),Z6943,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3716,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z882,Z4811,Z882,Z882⟩,⟨(R Z1788 u36 36),Z5781,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2607 u116 116),Z7258,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1090,Z4961,Z1090,Z1090⟩,⟨(R u7 Z1984 7),Z6641,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7641 u116 116),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z543,Z4247,Z543,Z543⟩,⟨(R u28 Z1290 28),Z5280,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2210 u44 44),(R Z6791 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z736 71),Z4674,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5488,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2440,Z7044,Z2440,Z2440⟩⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,⟨(R u84 Z906 84),Z4860,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1851 100),Z5838,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2651,(R Z7281 u116 116),Z2651,Z2651⟩⟩,⟨⟨Z446,Z4010,Z446,Z446⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R Z7840 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z577,Z4289,Z577,Z577⟩,⟨(R u28 Z1347 28),Z5322,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2233,(R Z6861 u116 116),Z2233,Z2233⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z779 u32 32),Z4745,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1701 65),Z5564,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2485 108),Z7171,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z317 7),Z3827,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z950 84),Z4887,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1905 117),Z6089,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2677 56),(R Z7395 u116 116),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,⟨(R u71 Z1171 71),Z5194,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),Z6748,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3018⟩,⟨⟨Z631,Z4338,Z631,Z631⟩,⟨(R Z1391 u92 92),Z5371,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2281 108),Z6887,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3661,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,Z4788,Z806,Z806⟩,⟨Z1743,Z5741,Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z7203,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,Z4938,Z1051,Z1051⟩,⟨Z1951,Z6322,Z1951,Z1951⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7486 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z503,Z4103,Z503,Z503⟩,⟨(R u57 Z1242 57),Z5225,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z6767,Z2131,Z2131⟩,(R u121 Z3060 121)⟩,⟨⟨Z660,Z4415,Z660,Z660⟩,⟨(R Z1472 u61 61),Z5397,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2330,Z6908,Z2330,Z2330⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z705,Z4615,Z705,Z705⟩,⟨(R u63 Z1572 63),Z5467,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,Z6976,Z2401,Z2401⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R Z888 u20 20),Z4819,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1792 100),Z5796,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2612 u116 116),(R Z7263 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3982,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1101 u54 54),Z4972,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1992 7),Z6654,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),(R Z7703 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z547,Z4259,Z547,Z547⟩,⟨(R u28 Z1302 28),Z5292,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u108 Z2216 108),Z6811,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z745 71),Z4701,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5497,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R Z2451 u127 127),Z7071,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R Z297 u69 69),Z3776,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z910,Z4866,Z910,Z910⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5986,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2657,(R Z7290 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z456,Z4015,Z456,Z456⟩,⟨(R u7 Z1141 7),Z5027,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨(R u108 Z585 108),Z4305,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1358,Z5331,Z1358,Z1358⟩,⟨(R u108 Z2269 108),Z6868,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z785,Z4769,Z785,Z785⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u108 Z2491 108),Z7182,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3831,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z999 84),Z4921,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1914 117),Z6114,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z7455,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z483,Z4062,Z483,Z483⟩,⟨Z1182,Z5200,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6752,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3022 57)⟩,⟨⟨Z641,Z4347,Z641,Z641⟩,⟨(R u28 Z1404 28),Z5376,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6892,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3428⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3672,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z825 1),Z4792,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1750 100),Z5755,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7214,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3875,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u117 Z1062 117),Z4944,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R Z7559 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z518,Z4190,Z518,Z518⟩,⟨(R u121 Z1265 121),Z5230,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6773,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R (R Z3092 u44 44) u64 64)⟩,⟨⟨(R Z675 u46 46),Z4547,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1487,Z5406,Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z6912,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z714 7),Z4642,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1582 96),Z5474,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u63 Z2409 63),(R Z7014 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨Z285,Z3739,Z285,Z285⟩,⟨Z895,Z4849,Z895,Z895⟩,⟨(R u100 Z1797 100),Z5805,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2620,Z7269,Z2620,Z2620⟩⟩,⟨⟨(R u65 Z422 65),Z3987,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1108,Z5005,Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6677,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z7732 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4274,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5305,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u108 Z2221 108),Z6817,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z751 71),Z4735,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1669 1),Z5537,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2463,Z7104,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z305 7),Z3783,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z938 u20 20),Z4871,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u53 53),(R Z6022 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2661 u116 116),Z7300,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z467,Z4023,Z467,Z467⟩,⟨(R u7 Z1148 7),Z5034,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u36 36),Z6734,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z599,Z4326,Z599,Z599⟩,⟨Z1381,Z5335,Z1381,Z1381⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6876 u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z795,Z4775,Z795,Z795⟩,⟨Z1730,Z5711,Z1730,Z1730⟩,⟨Z2500,Z7193,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z330 71),Z3837,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4927,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1928,Z6181,Z1928,Z1928⟩,⟨(R u117 Z2761 117),(R Z7466 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z487,Z4081,Z487,Z487⟩,⟨(R u84 Z1209 84),Z5206,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),Z6758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z649 u69 69),Z4362,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5383,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨(R u108 Z2291 108),Z6896,(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3439⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3691,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z847 65),Z4799,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1754 100),Z5762,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7226,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3879,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,Z4950,Z1076,Z1076⟩,⟨Z1971,Z6510,Z1971,Z1971⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7598,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z525,Z4199,Z525,Z525⟩,⟨(R u121 Z1274 121),Z5268,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),Z6780,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 Z3201 126)⟩,⟨⟨Z679,Z4567,Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),Z5423,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6921,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z722 7),Z4654,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1640 96),Z5481,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2428,Z7039,Z2428,Z2428⟩⟩,⟨⟨Z289,Z3758,Z289,Z289⟩,⟨(R u84 Z902 84),Z4853,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1817,Z5821,Z1817,Z1817⟩,⟨Z2630,Z7275,Z2630,Z2630⟩⟩,⟨⟨(R u65 Z430 65),Z3993,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1126 u94 94),Z5013,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6701 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7816,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u28 Z563 28),Z4279,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨(R u108 Z2225 108),Z6851,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z765,Z4741,Z765,Z765⟩,⟨(R u65 Z1694 65),Z5546,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7153,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z3789,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z943,Z4878,Z943,Z943⟩,⟨Z1899,Z6041,Z1899,Z1899⟩,⟨Z2665,(R Z7305 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z473,Z4031,Z473,Z473⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2067 100),Z6741,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z625,Z4331,Z625,Z625⟩,⟨Z1387,Z5365,Z1387,Z1387⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6883 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z801 96),Z4779,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R Z1738 u36 36),Z5719,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u57 Z2515 57),Z7197,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4931,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z1946 u46 46),(R Z6226 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7477 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z491,Z4093,Z491,Z491⟩,⟨(R u96 Z1222 96),Z5214,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2123 121),Z6763,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z653,Z4386,Z653,Z653⟩,⟨Z1461,Z5390,Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z6902,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3447⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3710,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z854 65),Z4805,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5769,Z1763,Z1763⟩,⟨(R Z2581 u54 54),Z7242,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z4957,Z1082,Z1082⟩,⟨Z1975,Z6581,Z1975,Z1975⟩,⟨(R u56 Z2884 56),(R Z7625 u116 116),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z535,Z4227,Z535,Z535⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6786,Z2189,Z2189⟩,(R u126 Z3207 126)⟩,⟨⟨Z691,Z4583,Z691,Z691⟩,⟨(R u62 Z1510 62),Z5454,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2384 126),Z6937,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z702 u94 94),Z4602,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1553,Z5464,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6944 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z247,Z3718,Z247,Z247⟩,⟨Z883,Z4816,Z883,Z883⟩,⟨(R Z1789 u36 36),Z5790,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2608 u116 116),Z7259,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z386,Z3974,Z386,Z386⟩,⟨Z1093,Z4964,Z1093,Z1093⟩,⟨(R u7 Z1986 7),Z6642,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7658 u116 116),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z544,Z4254,Z544,Z544⟩,⟨(R u28 Z1291 28),Z5283,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2212 u44 44),Z6792,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z739 71),Z4675,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5489,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2448 u127 127),Z7048,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R Z294 u69 69),Z3763,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z907,Z4861,Z907,Z907⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5841,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2652,Z7282,Z2652,Z2652⟩⟩,⟨⟨Z450,Z4011,Z450,Z450⟩,⟨(R u7 Z1135 7),Z5022,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R Z7846 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4291,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u28 Z1349 28),Z5325,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2234,Z6864,Z2234,Z2234⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z781 u32 32),Z4746,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u65 Z1703 65),Z5566,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2487 108),Z7173,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3828,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z952 84),Z4889,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1908,Z6090,Z1908,Z1908⟩,⟨(R (R Z2690 u20 20) u36 36),Z7418,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z480,Z4055,Z480,Z480⟩,⟨(R u71 Z1172 71),Z5197,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z632,Z4342,Z632,Z632⟩,⟨(R Z1392 u92 92),Z5373,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6888,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3663,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z814 1),Z4789,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5745,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7204,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1053 117),Z4941,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1953,Z6329,Z1953,Z1953⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7498,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,⟨(R u57 Z1244 57),Z5226,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,(R Z3069 u127 127)⟩,⟨⟨Z664,Z4531,Z664,Z664⟩,⟨(R Z1473 u61 61),Z5398,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2332,Z6909,Z2332,Z2332⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z707 7),Z4622,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1574 u32 32),Z5468,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2402,(R Z6980 u116 116),Z2402,Z2402⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨(R u84 Z891 84),Z4820,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1793 100),Z5797,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2613,Z7264,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z415 65),Z3983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1102 u54 54),Z4973,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u7 Z1993 7),Z6661,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),(R Z7710 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z548,Z4270,Z548,Z548⟩,⟨Z1305,Z5296,Z1305,Z1305⟩,⟨(R u108 Z2217 108),Z6813,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3583,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),Z4702,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5501,Z1659,Z1659⟩,⟨(R Z2452 u127 127),(R Z7080 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z915,Z4868,Z915,Z915⟩,⟨(R (R u100 Z1867 100) u116 116),Z6010,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2658,Z7291,Z2658,Z2658⟩⟩,⟨⟨Z457,Z4018,Z457,Z457⟩,⟨(R u7 Z1143 7),Z5029,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2038 56),(R Z6729 u116 116),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u108 Z587 108),Z4306,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1367,Z5332,Z1367,Z1367⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6869,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z787 96),Z4770,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1717,Z5575,Z1717,Z1717⟩,⟨(R u108 Z2493 108),Z7185,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z327 71),Z3832,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1002 84),Z4922,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1919 u69 69),Z6122,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u117 Z2755 117),Z7456,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z484,Z4063,Z484,Z484⟩,⟨(R u56 Z1186 56),Z5201,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2097 57),Z6755,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z644,Z4350,Z644,Z644⟩,⟨(R u28 Z1410 28),Z5377,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6893,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3430⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3674,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z840 65),Z4793,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1751 100),Z5756,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2547 121),Z7220,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3876,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u117 Z1064 117),Z4945,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1960,Z6390,Z1960,Z1960⟩,⟨Z2825,(R Z7564 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z519,Z4191,Z519,Z519⟩,⟨(R u121 Z1268 121),Z5233,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),Z6774,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R Z676 u46 46),Z4554,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1490,Z5410,Z1490,Z1490⟩,⟨(R Z2344 u125 125),(R Z6915 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z716 7),Z4643,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1584 96),Z5475,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u63 Z2411 63),(R Z7029 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z286,Z3741,Z286,Z286⟩,⟨Z897,Z4850,Z897,Z897⟩,⟨(R u100 Z1799 100),Z5809,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2621,(R Z7270 u116 116),Z2621,Z2621⟩⟩,⟨⟨(R u65 Z424 65),Z3989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6678,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z7780 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u28 Z554 28),Z4275,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5313,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u108 Z2222 108),Z6824,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z754,Z4736,Z754,Z754⟩,⟨(R u1 Z1672 1),Z5540,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7105 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3784,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z940 u20 20),Z4874,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u53 53),Z6029,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2662 u116 116),Z7301,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z469,Z4026,Z469,Z469⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2057 100),Z6735,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z609,Z4327,Z609,Z609⟩,⟨Z1384,Z5338,Z1384,Z1384⟩,⟨(R u108 Z2274 108),Z6877,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z796 96),Z4776,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1732,Z5712,Z1732,Z1732⟩,⟨Z2504,Z7194,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4928,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,Z6213,Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z7468,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,⟨(R u96 Z1210 96),Z5208,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2117 121),Z6759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z650 u69 69),Z4363,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1447,Z5384,Z1447,Z1447⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,Z3441⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3696,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z849 65),Z4802,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5763,Z1755,Z1755⟩,⟨Z2560,Z7227,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z363 71),Z3880,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z4952,Z1077,Z1077⟩,⟨Z1972,Z6514,Z1972,Z1972⟩,⟨(R u117 Z2863 117),Z7602,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z529,Z4211,Z529,Z529⟩,⟨(R u121 Z1276 121),Z5269,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),Z6781,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u126 Z3202 126)⟩,⟨⟨Z680,Z4570,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z5424,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z6926,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z723 7),Z4655,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1641 96),Z5482,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2429,Z7040,Z2429,Z2429⟩⟩,⟨⟨Z290,Z3759,Z290,Z290⟩,⟨(R u84 Z903 84),Z4854,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1845 100),Z5823,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2632,(R Z7276 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z3994,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1127 u94 94),Z5014,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6702 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R Z7830 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z568 u44 44),Z4283,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u28 Z1342 28),Z5319,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2226,(R Z6854 u116 116),Z2226,Z2226⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z771,Z4742,Z771,Z771⟩,⟨(R u65 Z1695 65),Z5549,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7156 u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3799,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z945 84),Z4881,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u117 Z1900 117),Z6054,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2667 56),Z7306,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,⟨(R u71 Z1165 71),Z5045,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2069 100),Z6743,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z626,Z4333,Z626,Z626⟩,⟨(R Z1388 u92 92),Z5366,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2278 108),Z6884,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,Z4782,Z802,Z802⟩,⟨(R u100 Z1739 100),Z5730,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u57 Z2516 57),Z7199,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),Z6258,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7478,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z492,Z4095,Z492,Z492⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5215,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u121 Z2125 121),Z6764,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z654,Z4394,Z654,Z654⟩,⟨(R Z1469 u61 61),Z5391,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6903,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3712,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),Z4806,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨(R Z2582 u54 54),(R Z7246 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1084,Z4958,Z1084,Z1084⟩,⟨Z1976,Z6617,Z1976,Z1976⟩,⟨(R u56 Z2885 56),(R Z7630 u116 116),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z538,Z4231,Z538,Z538⟩,⟨Z1282,Z5277,Z1282,Z1282⟩,⟨Z2200,Z6787,Z2200,Z2200⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z693,Z4590,Z693,Z693⟩,⟨(R u62 Z1518 62),Z5455,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2386 126),Z6939,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z703 u94 94),Z4603,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 Z1566 63),Z5465,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),Z6945,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨Z884,Z4817,Z884,Z884⟩,⟨(R Z1790 u36 36),Z5791,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2610 u116 116),Z7260,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z387,Z3975,Z387,Z387⟩,⟨(R Z1098 u54 54),Z4968,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1987 7),(R Z6646 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7670,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z545,Z4255,Z545,Z545⟩,⟨(R u28 Z1299 28),Z5285,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2213 u44 44),Z6801,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z740 71),Z4686,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5492,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2449,(R Z7051 u116 116),Z2449,Z2449⟩⟩,⟨⟨(R Z295 u69 69),Z3764,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z908,Z4862,Z908,Z908⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5845,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2655,(R Z7285 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z452,Z4013,Z452,Z452⟩,⟨(R u7 Z1137 7),Z5023,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6723,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R Z7852 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 Z581 108),Z4294,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u28 Z1351 28),Z5329,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2235,Z6866,Z2235,Z2235⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z783 u32 32),Z4749,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1704 65),Z5567,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,Z7179,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z969,Z4892,Z969,Z969⟩,⟨(R u117 Z1909 117),(R Z6094 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7429,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z481,Z4058,Z481,Z481⟩,⟨(R u71 Z1174 71),Z5198,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6750,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3020 57)⟩,⟨⟨Z635,Z4343,Z635,Z635⟩,⟨(R u28 Z1397 28),Z5374,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6889,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z817 1),Z4790,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5753,Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z7212,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3873,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u117 Z1056 117),Z4942,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z6337,Z1954,Z1954⟩,⟨(R u126 Z2815 126),(R Z7510 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,⟨(R u57 Z1245 57),Z5228,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,Z6771,Z2145,Z2145⟩,Z3071⟩,⟨⟨Z666,Z4535,Z666,Z666⟩,⟨Z1484,Z5401,Z1484,Z1484⟩,⟨Z2336,Z6910,Z2336,Z2336⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1580 96),Z5471,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u63 Z2404 63),(R Z6990 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨Z269,Z3737,Z269,Z269⟩,⟨(R u84 Z892 84),Z4821,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1794 100),Z5800,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2616,Z7266,Z2616,Z2616⟩⟩,⟨⟨(R u65 Z418 65),Z3985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1103,Z4974,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6662,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z7724,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4271,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1313,Z5298,Z1313,Z1313⟩,⟨(R u108 Z2219 108),Z6815,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3317⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3585,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z748 71),Z4703,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),Z5532,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u127 127),Z7082,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 Z302 7),Z3780,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z917,Z4869,Z917,Z917⟩,⟨Z1871,Z6017,Z1871,Z1871⟩,⟨Z2659,(R Z7292 u116 116),Z2659,Z2659⟩⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,⟨(R u7 Z1145 7),Z5030,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z6731,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u108 Z590 108),Z4307,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1378,Z5333,Z1378,Z1378⟩,⟨(R u108 Z2271 108),(R Z6872 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z790 96),Z4773,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1720,Z5579,Z1720,Z1720⟩,⟨Z2495,Z7187,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z328 71),Z3833,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1008 84),Z4923,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6126,Z1924,Z1924⟩,⟨(R u117 Z2757 117),(R Z7459 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z485,Z4065,Z485,Z485⟩,⟨(R u56 Z1198 56),Z5202,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u57 Z2099 57),Z6756,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z646 u69 69),Z4351,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5380,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u108 Z2287 108),Z6894,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3432⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3675,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z843 65),Z4794,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1752 100),Z5759,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2548 121),Z7224,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u117 Z1067 117),Z4946,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z6438,Z1966,Z1966⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7565,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z522,Z4194,Z522,Z522⟩,⟨(R u121 Z1270 121),Z5259,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6777 u116 116),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R Z677 u46 46),Z4563,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5420,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z6916,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z719 7),Z4650,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1585 96),Z5476,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u63 Z2413 63),(R Z7034 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z287,Z3754,Z287,Z287⟩,⟨Z899,Z4851,Z899,Z899⟩,⟨Z1805,Z5817,Z1805,Z1805⟩,⟨Z2623,Z7271,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z427 65),Z3990,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1118,Z5007,Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z6682 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R Z7789 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z558 28),Z4277,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1339 u94 94),Z5316,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2223 108),(R Z6827 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,Z4737,Z758,Z758⟩,⟨(R u65 Z1689 65),Z5542,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7143 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3786,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z941 u20 20),Z4876,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1897 u53 53),Z6030,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2663 u116 116),Z7302,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z470,Z4027,Z470,Z470⟩,⟨(R u71 Z1158 71),Z5037,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6736,Z2058,Z2058⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z620,Z4329,Z620,Z620⟩,⟨Z1385,Z5363,Z1385,Z1385⟩,⟨(R u108 Z2275 108),(R Z6881 u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3384⟩⟩,⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨(R u96 Z798 96),Z4777,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1734 u36 36),Z5715,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,Z7195,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4929,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1937,Z6222,Z1937,Z1937⟩,⟨(R (R u117 Z2766 117) u125 125),Z7469,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z489,Z4083,Z489,Z489⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5212,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u121 Z2119 121),Z6761,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z651 u69 69),Z4379,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1450,Z5385,Z1450,Z1450⟩,⟨Z2310,(R Z6899 u116 116),Z2310,Z2310⟩,Z3443⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3707,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z851 65),Z4803,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨Z2563,Z7240,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z364 71),Z3881,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1078,Z4955,Z1078,Z1078⟩,⟨Z1973,Z6521,Z1973,Z1973⟩,⟨(R u117 Z2864 117),(R Z7603 u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z531,Z4215,Z531,Z531⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),Z6784,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3204 126)⟩,⟨⟨Z683,Z4571,Z683,Z683⟩,⟨(R u62 Z1507 62),Z5425,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2380 126),(R Z6930 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z725 7),Z4666,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1642 96),Z5483,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2431,Z7041,Z2431,Z2431⟩⟩,⟨⟨Z291,Z3760,Z291,Z291⟩,⟨(R u84 Z904 84),Z4857,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5826,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2634,Z7277,Z2634,Z2634⟩⟩,⟨⟨Z436,Z3995,Z436,Z436⟩,⟨(R Z1128 u94 94),Z5015,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z6705,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z7831,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z573,Z4286,Z573,Z573⟩,⟨(R u28 Z1343 28),Z5320,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2230,Z6857,Z2230,Z2230⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z773,Z4743,Z773,Z773⟩,⟨(R u65 Z1698 65),Z5552,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z7158,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z315 7),Z3823,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z947 84),Z4883,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,Z6058,Z1902,Z1902⟩,⟨Z2668,Z7367,Z2668,Z2668⟩⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,⟨(R u71 Z1167 71),Z5049,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R Z6746 u116 116),Z2071,Z2071⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z628,Z4334,Z628,Z628⟩,⟨(R Z1389 u92 92),Z5367,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6885,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z803 96),Z4784,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1740 100),Z5736,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2521 57),(R Z7200 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1046 u53 53),Z4935,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6273,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7481 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z493,Z4098,Z493,Z493⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6765,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z655,Z4403,Z655,Z655⟩,⟨(R Z1470 u61 61),Z5392,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6905,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3713,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z859,Z4807,Z859,Z859⟩,⟨Z1779,Z5774,Z1779,Z1779⟩,⟨(R Z2585 u54 54),Z7247,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z368 71),Z3885,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1087,Z4959,Z1087,Z1087⟩,⟨Z1977,Z6633,Z1977,Z1977⟩,⟨(R u56 Z2888 56),Z7631,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z540,Z4235,Z540,Z540⟩,⟨Z1288,Z5278,Z1288,Z1288⟩,⟨Z2204,Z6788,Z2204,Z2204⟩,(R u63 Z3231 63)⟩,⟨⟨Z696,Z4594,Z696,Z696⟩,⟨(R u62 Z1519 62),Z5456,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2388 126),Z6940,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44008 ok44008)
