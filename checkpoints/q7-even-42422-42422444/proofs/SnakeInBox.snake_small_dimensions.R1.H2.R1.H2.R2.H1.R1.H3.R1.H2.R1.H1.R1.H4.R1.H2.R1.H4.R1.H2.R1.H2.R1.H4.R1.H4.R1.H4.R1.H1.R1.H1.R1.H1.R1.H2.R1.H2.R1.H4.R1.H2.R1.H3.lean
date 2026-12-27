import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s21486 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008918476045942860) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 9150566950839874437184) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724082885) (lf 936849887495585812) (lf 114912724082885) (lf 114912724082885)) (lf 17114783975)) (node (node (lf 81000833945388945089052676) (lf 9150593950447406153752) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1035944469642133588) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 828759099599880230) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162391)) (node (node (lf 117108525703317) (lf 116553870114856) (lf 117108525703317) (lf 117108525703317)) (node (lf 104466222563498) (lf 7674512142180183867400) (lf 104466222563498) (lf 104466222563498)) (lf 140202833862863) (lf 3457387)) (node (node (lf 2214846487) (lf 1026930672914726964) (lf 2214846487) (lf 2214846487)) (node (lf 42336097181763) (lf 7674728314962298044424) (lf 42336097181763) (lf 42336097181763)) (lf 827465) (lf 1116978478823964700))) (node (node (node (lf 1597579) (lf 1035947770391609434) (lf 1597579) (lf 1597579)) (node (lf 2751782921) (lf 9150566955237920948296) (lf 2751782921) (lf 2751782921)) (node (lf 5302214727) (lf 936849887629803542) (lf 5302214727) (lf 5302214727)) (lf 2089087)) (node (node (lf 1433745) (lf 954848888547082268) (lf 1433745) (lf 1433745)) (node (lf 105564995961004) (lf 8486529217773582450784) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843353) (lf 855785096081817648) (lf 1843353) (lf 1843353)) (lf 3244331)) (node (node (lf 1253401) (lf 1117002666804314152) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 6125012661583527231496) (lf 12953575583) (lf 12953575583)) (lf 15101206689) (lf 3449251)) (node (node (lf 14966841503) (lf 1117015860944044084) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 7453151215494289850380) (lf 125908377247941) (lf 125908377247941)) (lf 15906480301) (lf 125353654517800))) (node (node (node (lf 13221601413) (lf 126453166194790) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 8486457149184428113996) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 8781650062872800903194) (lf 5436448841) (lf 5436448841)) (lf 17249067257)) (node (node (lf 2214731785) (lf 8412616103305648078876) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1103464381204840456) (lf 1499191) (lf 1499191)) (node (lf 6376087635) (lf 7674737351848366751806) (lf 6376087635) (lf 6376087635)) (lf 3408193)) (node (node (lf 6789122479188201341064) (lf 1117015860944044072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389105) (lf 6493992579054663139336) (lf 106115691389105) (lf 106115691389105)) (lf 125909316706469) (lf 702645114081869848)) (node (node (lf 123708011454621) (lf 8043735279319965663286) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 909828289194442764) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 123154362794036))) (node (node (node (lf 684626317392527492) (lf 9150359763266782461976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8707709976289488486564) (lf 1117004865827848268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 8781532972581023940640) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 1812127763) (lf 8486511165991677591580) (lf 1812127763) (lf 1812127763)) (node (lf 106115288719513) (lf 6272523563778688778248) (lf 106115288719513) (lf 106115288719513)) (lf 745501) (lf 3293515)) (node (node (lf 2214830101) (lf 954857686116761644) (lf 2214830101) (lf 2214830101)) (node (lf 9445602264933327044768) (lf 8191120055436793167880) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1108016365720846534) (lf 1026904286984699928)) (node (node (lf 12013854883) (lf 9371981917422762115126) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 7305604288900155785236) (lf 58829979623499) (lf 58829979623499)) (lf 1728691) (lf 1026926277217255488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901276059746388) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 7822338331533634011208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 7453376399873705295892) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943)) (node (node (lf 112711552868493) (lf 9372062965723380514840) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 9372062998708729348180) (lf 16040452267) (lf 16040452267)) (node (lf 1826967) (lf 891813892429758502) (lf 1826967) (lf 1826967)) (lf 3293463)) (node (node (lf 954848893111279762) (lf 900819985864507432) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 104465551409306) (lf 5903633718300100444168) (lf 104465551409306) (lf 104465551409306)) (lf 140202699612367) (lf 3375473)) (node (node (lf 6375596059) (lf 1026932871938015284) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 8191246156226359771144) (lf 55531042054213) (lf 55531042054213)) (lf 6778593321) (lf 100064618266664))) (node (node (node (lf 7158066364012550996100) (lf 1026943869671735392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 8486529204579442917448) (lf 3288670217) (lf 3288670217)) (node (lf 14027448523) (lf 7674737329858134196246) (lf 14027448523) (lf 14027448523)) (lf 1720444884563509310)) (node (node (lf 1695883) (lf 7822239228152575868956) (lf 1695883) (lf 1695883)) (node (lf 105564995944592) (lf 1035951066711900256) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101239497) (lf 7674737344151785357360) (lf 15101239497) (lf 15101239497)) (lf 3440941)) (node (node (lf 18143619751945) (lf 981901273039798312) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 7305604282303086018568) (lf 12819292319) (lf 12819292319)) (lf 1859683) (lf 3219847)) (node (node (lf 53330676293661) (lf 1144039658134208564) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172896167502018) (lf 7010456379322219577356) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8523735147) (lf 136348502523944))) (node (node (node (lf 1105927) (lf 136348502524010) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 8265123241897275113548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573325) (lf 7231871362397781671968) (lf 123709085573325) (lf 123709085573325)) (lf 17249018049)) (node (node (lf 5436219409) (lf 918820093004709916) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1103490769752735756) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107521051) (lf 7674755369545411149892) (lf 6107521051) (lf 6107521051)) (lf 3522881)) (node (node (lf 120407194837147) (lf 1144050653250650152) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744801) (lf 6272640657369000624136) (lf 141300197744801) (lf 141300197744801)) (lf 1099004218327990436) (lf 774702708119928856)) (node (node (lf 8265006124671624773784) (lf 9150539923744552026166) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5436416071) (lf 7674737324360576057356) (lf 5436416071) (lf 5436416071)) (lf 811091) (lf 126453166161972))) (node (node (node (lf 1138699) (lf 8043681219631762702360) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 8486484175180238897236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 828753601907441700) (lf 14295916691) (lf 14295916691)) (lf 3178765)) (node (node (lf 14161191059) (lf 1026906484061798428) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897432) (lf 7674476113383164837896) (lf 105565532897432) (lf 105565532897432)) (lf 696397) (lf 3318163)) (node (node (lf 88521223397517) (lf 981879283881033772) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 855785093397463048) (lf 5033746499) (lf 5033746499)) (lf 1108016365720617126) (lf 85771235426332)) (node (node (lf 8338730055520019054755) (lf 8265042170506912530496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 6493974571253223391252) (lf 120410416455883) (lf 120410416455883)) (lf 2007253) (lf 918844284206678088)))) (node (node (node (node (lf 1335429) (lf 1117009264881107028) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 9150503904843137646664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323533) (lf 8191048005539336503318) (lf 130306155323533) (lf 130306155323533)) (lf 17249018041)) (node (node (lf 112711552966797) (lf 1008892084880736284) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 9371954915616207143002) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 7453376409769309945894) (lf 14161600663) (lf 14161600663)) (lf 3277083)) (node (node (lf 1237015) (lf 954868679756480552) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 6493929528659879837704) (lf 12953559213) (lf 12953559213)) (lf 6510338081) (lf 3359091)) (node (node (lf 10805829787) (lf 1008922871206674484) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 5682263784414951669772) (lf 117111747289283) (lf 117111747289283)) (lf 8120770601) (lf 109960223064104))) (node (node (node (lf 1409392645) (lf 1117015861950873696) (lf 1409392645) (lf 1409392645)) (node (lf 10994736874783114616842) (lf 9150620998433449492552) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13893198023) (lf 6272613645666841002010) (lf 13893198023) (lf 13893198023)) (lf 141304358887615)) (node (node (lf 1433759) (lf 7822284264148849655836) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 9372063005305799114848) (lf 12282388643) (lf 12282388643)) (node (lf 14295834777) (lf 909834889216999492) (lf 14295834777) (lf 14295834777)) (lf 3391797)) (node (node (lf 10805780631) (lf 116555346772008) (lf 10805780631) (lf 10805780631)) (node (lf 9371810785588483047582) (lf 6493974564656153624584) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15369789635) (lf 3408255)) (node (node (lf 87046201075363972919787536) (lf 8265042165009354391606) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 7010483400919983849484) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 140203773452495) (lf 900814492802809900))) (node (node (node (lf 581639) (lf 7379400274593406222360) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 9371927886321861476428) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 7305703374689027883040) (lf 123709085524113) (lf 123709085524113)) (lf 3195139)) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1103490771094913056) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 8781650092559614853200) (lf 122060489244874) (lf 122060489244874)) (lf 3227975)) (node (node (lf 14698111123) (lf 8043681230626878980140) (lf 14698111123) (lf 14698111123)) (node (lf 106115288670369) (lf 7453232278088559411208) (lf 106115288670369) (lf 106115288670369)) (lf 7449927751) (lf 864774700399067160)) (node (node (lf 2617548835) (lf 9150566945342316298294) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 828744804740546580) (lf 44535120437257) (lf 44535120437257)) (lf 2023669) (lf 136348770959412))) (node (node (node (lf 614411) (lf 8043699234030272217112) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 8412724220483030745172) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 7231889378995314442276) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 29139004497941) (lf 1116978477548781596) (lf 29139004497941) (lf 29139004497941)) (node (lf 1116998273120780440) (lf 6051198663690790535176) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 69825498701915) (lf 3375461)) (node (node (lf 103914654638229) (lf 9150611975841031946284) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235326147) (lf 936849886690279432) (lf 15235326147) (lf 15235326147)) (lf 6913040425) (lf 864776899690758172)) (node (node (lf 55528894308389) (lf 8043699256020504772672) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 8191075026037589147668) (lf 981897982156300426) (lf 981897982156300426)) (lf 8121147447) (lf 1026930675263766600)))) (node (node (node (node (lf 1335431) (lf 1008926172627337306) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8486457146985404858440) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027648652) (lf 7674593214670058078230) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2105533)) (node (node (lf 81605370723245044590002182) (lf 7379472334386467536924) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477609) (lf 9371972930014716657754) (lf 4362477609) (lf 4362477609)) (node (lf 2040021) (lf 8781587019075087368230) (lf 2040021) (lf 2040021)) (lf 3211559)) (node (node (lf 100615582834835) (lf 981894675969933352) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823350956087) (lf 7453160220494521352200) (lf 69823350956087) (lf 69823350956087)) (lf 15101321377) (lf 3252619)) (node (node (lf 10671579287) (lf 1026940568519524404) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 6272559594774731063308) (lf 125907840344261) (lf 125907840344261)) (lf 1630363545428901930) (lf 116557561364520))) (node (node (node (lf 11074084997) (lf 1035953267681312868) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 9372062992111659581512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 936849887898239002) (lf 16040714439) (lf 16040714439)) (lf 1153061708850118846)) (node (node (lf 1140957193) (lf 7527172387765978988572) (lf 1140957193) (lf 1140957193)) (node (lf 169328347856932) (lf 1117019159479009382) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950489) (lf 1071965575314260038) (lf 16711950489) (lf 16711950489)) (lf 3522869)) (node (node (lf 12416393365) (lf 1117012562409111592) (lf 12416393365) (lf 12416393365)) (node (lf 175926223028256) (lf 7674566185375712411656) (lf 175926223028256) (lf 175926223028256)) (lf 1035953273856082082) (lf 100064618266635)) (node (node (lf 106113677893785) (lf 8043699250522946633782) (lf 106113677893785) (lf 106113677893785)) (node (lf 15503794375) (lf 7305658327697637818380) (lf 15503794375) (lf 15503794375)) (lf 131407076245678) (lf 1116987274916986924))) (node (node (node (lf 1630343) (lf 954846689523728408) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9150593979034708475980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322190992) (lf 1071957877122252832) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3449251)) (node (node (lf 14027071633) (lf 9371900838335818137628) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 5682227753418909384712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999919527894007962) (lf 3162443)) (node (node (lf 18143888236557) (lf 8265060173910305767468) (lf 18143888236557) (lf 18143888236557)) (node (lf 7121298999747529801888) (lf 6494019600652427411464) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 131407143526599) (lf 954846692946640920)) (node (node (lf 11476967587) (lf 9371954895824997842998) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 6125012668180596998164) (lf 114912455598217) (lf 114912455598217)) (lf 2023635) (lf 1035927979182309430))) (node (node (node (lf 1663115) (lf 9150539907251877609496) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 9371954912317672259668) (lf 4228243495) (lf 4228243495)) (node (lf 5704818709) (lf 7453277329477995986980) (lf 5704818709) (lf 5704818709)) (lf 3260687)) (node (node (lf 83418980732527781374738436) (lf 1008900880973791272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259563) (lf 7010429355525432049672) (lf 12819259563) (lf 12819259563)) (lf 123710025195727) (lf 3539301)) (node (node (lf 846764701413228684) (lf 1026920777309929524) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161633475) (lf 7674701293364533772296) (lf 14161633475) (lf 14161633475)) (lf 8121016393) (lf 954848892238331932)) (node (node (lf 94569074278532) (lf 8265096213702441074752) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 7305658332095684329492) (lf 44535388921925) (lf 44535388921925)) (lf 17114800375) (lf 1117002667811340360))))) (node (node (node (node (node (lf 286725) (lf 1026932874287022156) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 1008911876761583680) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323595) (lf 7305766418486741418004) (lf 130306155323595) (lf 130306155323595)) (lf 2089207)) (node (node (lf 81000834017446539126980612) (lf 9150611964845915668504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 9150621005030519259220) (lf 16040468655) (lf 16040468655)) (node (lf 1728711) (lf 7305703377987562766374) (lf 1728711) (lf 1728711)) (lf 3211543)) (node (node (lf 117108525670533) (lf 125351036878888) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466222563482) (lf 8191020976244990836744) (lf 104466222563482) (lf 104466222563482)) (lf 14967070927) (lf 3539307)) (node (node (lf 6375612447) (lf 1117002666804314164) (lf 6375612447) (lf 6375612447)) (node (lf 46734143692867) (lf 8191237149027105013768) (lf 46734143692867) (lf 46734143692867)) (lf 827433) (lf 94567328481320))) (node (node (node (lf 1335443) (lf 1117012563415990362) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 8412724213885960978504) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1071957876451164182) (lf 6375989323) (lf 6375989323)) (lf 69826438225983)) (node (node (lf 1695889) (lf 1008892084880834588) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 1026943867457142880) (lf 97318457409680) (lf 97318457409680)) (node (lf 2040009) (lf 936849889374634032) (lf 2040009) (lf 2040009)) (lf 3309867)) (node (node (lf 18143619768341) (lf 954875276826345512) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114341567) (lf 6272586614173472079880) (lf 17114341567) (lf 17114341567)) (lf 17248821409) (lf 3506553)) (node (node (lf 1318945) (lf 1144037459110920244) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8781316788803793485836) (lf 117111747289221) (lf 117111747289221)) (lf 130307430383788) (lf 126452897726504))) (node (node (node (lf 11074183301) (lf 1117019160485757030) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 954875278302806092) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 828752502127362080) (lf 6510223437) (lf 6510223437)) (lf 17249067233)) (node (node (lf 3288473609) (lf 9150485866255372320796) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 134702523547656) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 8781587032269226901566) (lf 6376087627) (lf 6376087627)) (lf 3440961)) (node (node (lf 10404098780955983101962) (lf 1035953265466703912) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 828752500516749320) (lf 106115691389089) (lf 106115691389089)) (lf 130307497435301) (lf 83571943735320)) (node (node (lf 123705863905425) (lf 8265096208204882935862) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453701) (lf 936849886958714892) (lf 44535120453701) (lf 44535120453701)) (lf 202317522141232) (lf 125353386082356))) (node (node (node (lf 7379382255801213173892) (lf 1116976278525083672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 9372062994310682837068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 7453376406470775062560) (lf 1745107) (lf 1745107)) (lf 3211529)) (node (node (lf 10134659219) (lf 1008892085552283676) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 6493884492663606050824) (lf 136902151184567) (lf 136902151184567)) (lf 794709) (lf 3473749)) (node (node (lf 2214830093) (lf 9150539918246993887276) (lf 2214830093) (lf 2214830093)) (node (lf 9445602263833815416992) (lf 828759097586614280) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1108016365720846502) (lf 1035911486239457304)) (node (node (lf 15235080355) (lf 1144014369366818870) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 8781343814799604269076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1108019663920054450) (lf 1035933476472012864)))) (node (node (node (node (lf 1106053) (lf 1008922873824018516) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8043699260418551283784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 7674737328758622568468) (lf 130305886871693) (lf 130305886871693)) (lf 2023607)) (node (node (lf 95118293049477) (lf 900805692213231644) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 8412724223781565628506) (lf 12819226791) (lf 12819226791)) (node (lf 2023623) (lf 936849888703545382) (lf 2023623) (lf 2023623)) (lf 3326231)) (node (node (lf 954846693886673028) (lf 918834384642424872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581245) (lf 6051207670890045292552) (lf 1581245) (lf 1581245)) (lf 140202699612319) (lf 3408241)) (node (node (lf 4228112407) (lf 112157300195380) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 8781541966586139164680) (lf 55531042086981) (lf 55531042086981)) (lf 991305) (lf 100064886702120))) (node (node (node (lf 872488965) (lf 1035951068658057312) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1026930673317609544) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 8191246163922941165590) (lf 14027448519) (lf 14027448519)) (lf 1720444884026638398)) (node (node (lf 1302663) (lf 8264961085922410414108) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 9150621011627589025888) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 891817192172601406) (lf 16711950549) (lf 16711950549)) (lf 3457325)) (node (node (lf 1261025489527668744) (lf 1008922871206674472) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17114325175) (lf 7453178234893030866952) (lf 17114325175) (lf 17114325175)) (lf 7181475939) (lf 3416479)) (node (node (lf 53330676293657) (lf 1117019159478976564) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 7305604284502109274124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8523735143) (lf 136348770959400))) (node (node (node (lf 73735) (lf 136348770959466) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 8412697194487219961932) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 7305658338692754096160) (lf 123709085573321) (lf 123709085573321)) (lf 17248821441)) (node (node (lf 9731940489) (lf 9150503880653881835548) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 134702523645972) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 8781560015069509140550) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 10537361555) (lf 1116987273641361452) (lf 10537361555) (lf 10537361555)) (node (lf 106115557171377) (lf 6494001586253917896712) (lf 106115557171377) (lf 106115557171377)) (lf 9003074083391570215076) (lf 83571943833624)) (node (node (lf 8265006124671624773776) (lf 8265123229802647207990) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453641) (lf 5903633724897170210836) (lf 44535120453641) (lf 44535120453641)) (lf 811059) (lf 9060565044))) (node (node (node (lf 106507) (lf 8265042148516679974936) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 981901274113589332) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 7674593222366639472676) (lf 1794259) (lf 1794259)) (lf 3195149)) (node (node (lf 10403111059) (lf 9150611967044938924060) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 5534689829625983565832) (lf 136352328261814) (lf 136352328261814)) (lf 696349) (lf 3342687)) (node (node (lf 86322065875085) (lf 9150566939844758159404) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 882806691161735176) (lf 13356277955) (lf 13356277955)) (lf 9076870067985174806694) (lf 774704907143184412)) (node (node (lf 1351717) (lf 8412616123096857378880) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 828750302298767380) (lf 120410282221763) (lf 120410282221763)) (lf 2023543) (lf 954873081225707592)))) (node (node (node (node (lf 1597573) (lf 1117009265149542484) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 8043735289215570313288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697860) (lf 828750302432985110) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1153058410315284664)) (node (node (lf 6346382602072256233604) (lf 1026906483658653724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 8486529214475047567450) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568218308758) (lf 7674737338654227218470) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293467)) (node (node (lf 84022336846697872777953286) (lf 1116998268757737512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559197) (lf 828744803935240200) (lf 12953559197) (lf 12953559197)) (lf 1585320401457250336) (lf 3391859)) (node (node (lf 10805829783) (lf 116555346772020) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 5903624713299868942348) (lf 125907840311491) (lf 125907840311491)) (lf 61030076604459) (lf 109960491499560))) (node (node (node (lf 4630618117) (lf 1117015862219309152) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 9371981927318366765128) (lf 11745468587) (lf 11745468587)) (node (lf 14966972619) (lf 7010483408616565243930) (lf 14966972619) (lf 14966972619)) (lf 141304358756543)) (node (node (lf 1695903) (lf 8265006121918684200988) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 9150621013826612281444) (lf 12282388627) (lf 12282388627)) (node (lf 16711852185) (lf 936856486981271620) (lf 16711852185) (lf 16711852185)) (lf 3424565)) (node (node (lf 88520954912905) (lf 1117009263874179112) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 828750301493461000) (lf 1581121) (lf 1581121)) (lf 15369789603) (lf 3441023)) (node (node (lf 106113677910173) (lf 8412616117599299239990) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773452463) (lf 1026915282369413164))) (node (node (node (lf 1122439) (lf 9150287705672744402968) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 8412724216084984234060) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322191048) (lf 882806692772347936) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3252619)) (node (node (lf 10805715081) (lf 8486457122796149047324) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 1103489672657010736) (lf 105015642742935) (lf 105015642742935)) (lf 122060489244826) (lf 3260743)) (node (node (lf 8043492070650799079562) (lf 8265042159511796252716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197695665) (lf 7674593206973476683784) (lf 141300197695665) (lf 141300197695665)) (lf 7449927719) (lf 900803497418096664)) (node (node (lf 2885984291) (lf 8412724203990356328502) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 7305586274501646270484) (lf 4899512329) (lf 4899512329)) (lf 2007251) (lf 900819990092513334))) (node (node (node (lf 1155211) (lf 8265060162915189489688) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 8486511196778003169364) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 828759099465662500) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 46731190542357) (lf 1144000075715657756) (lf 46731190542357) (lf 46731190542357)) (node (lf 136352328261784) (lf 6124985639985762959368) (lf 136352328261784) (lf 136352328261784)) (lf 12913153249393756454942) (lf 3391845)) (node (node (lf 103914386137229) (lf 9150620983040286703660) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 999900281473581064) (lf 13624729795) (lf 13624729795)) (lf 991335) (lf 900805696441352220)) (node (node (lf 55528894341157) (lf 8265060184905422045248) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 8781370836397368541204) (lf 981896882577490058) (lf 981896882577490058)) (lf 8523800679) (lf 1026930675532202056)))) (node (node (node (node (lf 1597575) (lf 1026940570868416602) (lf 1597575) (lf 1597575)) (node (lf 2751782949) (lf 9150539933640156676168) (lf 2751782949) (lf 2751782949)) (node (lf 5436465227) (lf 8191102048734865047574) (lf 5436465227) (lf 5436465227)) (lf 2007277)) (node (node (lf 1187979) (lf 774704904928591900) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 9150621008329054142554) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745049) (lf 7305703380186586021930) (lf 1745049) (lf 1745049)) (lf 3309863)) (node (node (lf 12282175639) (lf 1008916274136809512) (lf 12282175639) (lf 12282175639)) (node (lf 11732417495893667069982) (lf 7674521149379438624776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 123710025113761) (lf 3375481)) (node (node (lf 12819095707) (lf 119853881704500) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 6493920523659648335884) (lf 112713432342661) (lf 112713432342661)) (lf 1630361895557480490) (lf 119856096297000))) (node (node (node (lf 13221568645) (lf 1035953267949748324) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8043735291414593568844) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8191210137324945391642) (lf 16040845519) (lf 16040845519)) (lf 1153061708849987774)) (node (node (lf 2214731789) (lf 7822320292945868685340) (lf 2214731789) (lf 2214731789)) (node (lf 169328347856916) (lf 9372063008604333998182) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711753881) (lf 936859785516154954) (lf 16711753881) (lf 16711753881)) (lf 3359031)) (node (node (lf 10805780617) (lf 1026943867054456872) (lf 10805780617) (lf 10805780617)) (node (lf 175926222913568) (lf 8191075019440519381000) (lf 175926222913568) (lf 175926222913568)) (lf 1876069) (lf 112159246352395)) (node (node (lf 123705863938201) (lf 8265060179407863906358) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503777987) (lf 7305703363693911605260) (lf 15503777987) (lf 15503777987)) (lf 139654017433774) (lf 109960223064116))) (node (node (node (lf 1122313) (lf 1026904284635398168) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 9371954907919625748556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 7305766425083811184672) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3482023)) (node (node (lf 14027202705) (lf 8265123215508996046876) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 5903588682303826657288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 794715) (lf 3195211)) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545776) (lf 828755799051681800) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407143526567) (lf 954846693215076376)) (node (node (lf 12013838499) (lf 9150611981338590085174) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 6272586620770541846548) (lf 13490495625) (lf 13490495625)) (lf 2023603) (lf 1116992772206690358))) (node (node (node (lf 1155085) (lf 8412697165899917639704) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1026937270387376212) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 7674737337554715590692) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 86321931657363) (lf 1116987273641295912) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819259547) (lf 7231790284410349322248) (lf 12819259547) (lf 12819259547)) (lf 140202833862875) (lf 3359083)) (node (node (lf 846763051944411276) (lf 1116992771199516724) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 8191210127429340741640) (lf 15235375299) (lf 15235375299)) (lf 8121016361) (lf 1008892087766876188)) (node (node (lf 125355869642914) (lf 9150539929242110165056) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388921869) (lf 8191102047635353419796) (lf 44535388921869) (lf 44535388921869)) (lf 16712130791) (lf 1117002668079775816))))) (node (node (node (node (node (lf 548869) (lf 1035940073810214988) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 9150593972437638709312) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 8191210134026410508308) (lf 114912724082829) (lf 114912724082829)) (lf 17114783927)) (node (node (lf 95118293082253) (lf 9150620972045170425880) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 9371981933915436531796) (lf 11745452199) (lf 11745452199)) (node (lf 1827015) (lf 7674638259462424887334) (lf 1827015) (lf 1827015)) (lf 3227927)) (node (node (lf 702645114753925252) (lf 126450682724392) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 104466222497946) (lf 8781316786604770230280) (lf 104466222497946) (lf 104466222497946)) (lf 17114587355) (lf 3244399)) (node (node (lf 2080595991) (lf 954875276826345524) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 7453376393276635529224) (lf 46734412161093) (lf 46734412161093)) (lf 8121000009) (lf 9060122664))) (node (node (node (lf 1597587) (lf 1117012563684425818) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 8486511190180933402696) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 8191210135125922136086) (lf 7449731147) (lf 7449731147)) (lf 1720444884563640414)) (node (node (lf 1302667) (lf 1116978477548339228) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 9150612004428334268512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1646745) (lf 1071957878195994672) (lf 1646745) (lf 1646745)) (lf 3375405)) (node (node (lf 13745439023113) (lf 1008918473160097832) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117047) (lf 6493947543058389352456) (lf 140200686117047) (lf 140200686117047)) (lf 141302345375905) (lf 3539321)) (node (node (lf 35736342732825) (lf 125351439925300) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311429) (lf 6125012663782550487052) (lf 125907840311429) (lf 125907840311429)) (lf 1957999) (lf 126453166161960))) (node (node (node (lf 13221666949) (lf 1117019160754192486) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 9150539935839179931724) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223433) (lf 7305649331493499338784) (lf 6510223433) (lf 6510223433)) (lf 17249067201)) (node (node (lf 3288604689) (lf 7822338307344378200092) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1103490769484300296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087579) (lf 7674737355146901635140) (lf 6376087579) (lf 6376087579)) (lf 3473729)) (node (node (lf 85232590831888008332066826) (lf 1117018059967332392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 7305649318299359805448) (lf 141300197744825) (lf 141300197744825)) (lf 1099008066820260036) (lf 83572212170776)) (node (node (lf 7084274890716363292816) (lf 8486457137089800208438) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4899528773) (lf 7305766414088694906892) (lf 4899528773) (lf 4899528773)) (lf 974947) (lf 125353654517812))) (node (node (node (lf 900799099506311300) (lf 9150404799263056248856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 8265123246295321624660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 7674737335355692335136) (lf 14698586323) (lf 14698586323)) (lf 3227913)) (node (node (lf 10403094675) (lf 9150593952646429409308) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297241) (lf 828739306377019400) (lf 136901614297241) (lf 136901614297241)) (lf 794701) (lf 3539285)) (node (node (lf 1946329101) (lf 8265123224305089069100) (lf 1946329101) (lf 1946329101)) (node (lf 4765294659) (lf 7305703361494888349704) (lf 4765294659) (lf 4765294659)) (lf 1071983720075411622) (lf 1116976279532273688)) (node (node (lf 12013887651) (lf 9372062982216054931510) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 6125039689778361270292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040053) (lf 1035933476740448320)))) (node (node (node (node (lf 1138821) (lf 1008922874092453972) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 8265060189303468556360) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 8191246162823429537812) (lf 130306155323589) (lf 130306155323589)) (lf 2039929)) (node (node (lf 112710479093893) (lf 918820090991149084) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 1008926170412744794) (lf 16040452263) (lf 16040452263)) (node (lf 1630359) (lf 1071957877524906022) (lf 1630359) (lf 1630359)) (lf 3490073)) (node (node (lf 954848892909928580) (lf 954863182198259752) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548461) (lf 6124994647185017716744) (lf 1548461) (lf 1548461)) (lf 9371954918371161129118) (lf 3457393)) (node (node (lf 6375596055) (lf 1117004865827602484) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 7674755336560062316552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 991273) (lf 105562176487464))) (node (node (node (lf 1409359877) (lf 1035951068926492768) (lf 1409359877) (lf 1409359877)) (node (lf 10994466657705893576714) (lf 9150611991234194735176) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966989007) (lf 8781587010278994346006) (lf 14966989007) (lf 14966989007)) (lf 141304358953183)) (node (node (lf 1433735) (lf 819740901202378780) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1117015860944126048) (lf 3691421747) (lf 3691421747)) (node (lf 15101239449) (lf 936853188446388286) (lf 15101239449) (lf 15101239449)) (lf 3522861)) (node (node (lf 101715094462613) (lf 1026937269984591912) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325167) (lf 6051252706886319079432) (lf 17114325167) (lf 17114325167)) (lf 7181492323) (lf 3359103)) (node (node (lf 87045020344130017658339344) (lf 1144050653250650164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412634141899923931268) (lf 6125039685380314759180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438324327) (lf 139647305891880))) (node (node (node (lf 188423) (lf 1144050653854679160) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 981896876067078220) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 7674593220167616217120) (lf 114912724066449) (lf 114912724066449)) (lf 1157564758855778496)) (node (node (lf 10805715085) (lf 8043735265026314502172) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 1103489670777962516) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8191291226307494019142) (lf 122610245001371) (lf 122610245001371)) (lf 3227973)) (node (node (lf 120407060603027) (lf 9150449846254446313516) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171361) (lf 828753600028393480) (lf 106115557171361) (lf 106115557171361)) (lf 1099008066820014244) (lf 83572212269080)) (node (node (lf 8265006124671624741008) (lf 8412697182392592056374) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899528713) (lf 6124994653782087483412) (lf 4899528713) (lf 4899528713)) (lf 679987) (lf 9329000500))) (node (node (node (lf 221195) (lf 8486403077401597247512) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 9150566961834990714964) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 8781397866791225835556) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 1035913683316555804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780440) (lf 5682263782215928414216) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 630813) (lf 3490145)) (node (node (lf 103914386186381) (lf 1008900881645305900) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 891813890416492552) (lf 13624713411) (lf 13624713411)) (lf 843877) (lf 85770967089180)) (node (node (lf 29140078370853) (lf 9150485886046581620800) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416439491) (lf 7010483405318030360596) (lf 120410416439491) (lf 120410416439491)) (lf 8523817079) (lf 981894678989979720)))) (node (node (node (node (lf 1138823) (lf 1144030862645379156) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 8265096218100487585864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062963875027697804) (lf 7305631311597431685142) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105589)) (node (node (lf 7526974222789667537028) (lf 1035913683047612444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288703017) (lf 1026940568922259546) (lf 3288703017) (lf 3288703017)) (node (lf 1843413) (lf 8781541983078813581350) (lf 1843413) (lf 1843413)) (lf 3211553)) (node (node (lf 10256524826167014998022) (lf 918844280247222312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12684992669) (lf 7231799291609604079624) (lf 12684992669) (lf 12684992669)) (lf 15101321425) (lf 3424627)) (node (node (lf 12819112095) (lf 1117009263874179124) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 6051198665889813790732) (lf 125908377182403) (lf 125908377182403)) (lf 1630363545429098570) (lf 112159514787880))) (node (node (node (lf 9463472261) (lf 1144037459715145824) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 1117002666804592712) (lf 11611234467) (lf 11611234467)) (node (lf 16040714443) (lf 7305631313796454940698) (lf 16040714443) (lf 16040714443)) (lf 140203773386943)) (node (node (lf 1695919) (lf 864776897476165660) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 1117018059967381604) (lf 1466531) (lf 1466531)) (node (lf 16711950537) (lf 936857586492899398) (lf 16711950537) (lf 16711950537)) (lf 3473717)) (node (node (lf 101715631349909) (lf 1144030862041055272) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356162593) (lf 7231844327605877866504) (lf 35738356162593) (lf 35738356162593)) (lf 15504007363) (lf 3473791)) (node (node (lf 123705863954589) (lf 9150485880549023481910) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 6493992581253686394892) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139654017630414) (lf 1035922481624170540))) (node (node (node (lf 1237127) (lf 900803493189976088) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 8486511192379956658252) (lf 130303739125901) (lf 130303739125901)) (node (lf 8265082710607389065360) (lf 891813892027105312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3318163)) (node (node (lf 14026940553) (lf 954848890023739420) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 5460866824533992112136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122060489179290) (lf 3293511)) (node (node (lf 1286173) (lf 9150485875051465343020) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 8191102041038283653128) (lf 141300197695649) (lf 141300197695649)) (lf 6912794663) (lf 900803497686532120)) (node (node (lf 2886000675) (lf 1008906379203444790) (lf 2886000675) (lf 2886000675)) (node (lf 5436416009) (lf 7674521155976508391444) (lf 5436416009) (lf 5436416009)) (lf 2007219) (lf 954863185621057590))) (node (node (node (lf 1269899) (lf 9150503878454858579992) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1008922871877861460) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 7010555471708161441828) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 46732801155093) (lf 954857684640038952) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819341467) (lf 6493920521460625080328) (lf 12819341467) (lf 12819341467)) (lf 12913288357932668928030) (lf 3424613)) (node (node (lf 720662262378037388) (lf 9372062976718496792620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 1071957875511640072) (lf 14161600707) (lf 14161600707)) (lf 843849) (lf 900805696709787676)) (node (node (lf 125905692565667) (lf 9150503900445091135552) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 6493992585651732906004) (lf 981897982089117834) (lf 981897982089117834)) (lf 8523800631) (lf 1035937874518523976)))) (node (node (node (node (lf 1204363) (lf 1026940571136852058) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 8265123239698251857992) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 828759098526138390) (lf 5436465223) (lf 5436465223)) (lf 1941693)) (node (node (lf 1187975) (lf 9150359765465805717532) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1117012562409242714) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843401) (lf 7674737340853250474026) (lf 1843401) (lf 1843401)) (lf 3162411)) (node (node (lf 12282159251) (lf 1026930672914726952) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 8191029983444245594120) (lf 12953575607) (lf 12953575607)) (lf 141302345490593) (lf 3408249)) (node (node (lf 14966579355) (lf 1117012562409111604) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 7010429357724455305228) (lf 125908377215173) (lf 125908377215173)) (lf 15906676941) (lf 123154362794024))) (node (node (node (lf 10000375941) (lf 1117018060974129252) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8265096220299510841420) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7674737332057157451802) (lf 1712209) (lf 1712209)) (lf 1153061708313116862)) (node (node (lf 3288473613) (lf 8043681221830785957916) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 1144050653250650218) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117015867118911640) (lf 999913478834339920) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3309887)) (node (node (lf 12416458905) (lf 1035951066443415592) (lf 12416458905) (lf 12416458905)) (node (lf 106115691421881) (lf 6125057697579801018376) (lf 106115691421881) (lf 106115691421881)) (lf 1603336999258325028) (lf 123154362793995)) (node (node (lf 106113677893777) (lf 9150503894947532996662) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 8781442889593360089100) (lf 15503843527) (lf 15503843527)) (lf 1144045712428351662) (lf 116557292929076))) (node (node (node (lf 40134926082057) (lf 1035911484024356888) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 9150611993433217990732) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 7305793446681575456800) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3514795)) (node (node (lf 1543675923) (lf 9150566931048665137180) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 6051162634893771505672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 745557) (lf 3244363)) (node (node (lf 1946378253) (lf 8043735273822407524396) (lf 1946378253) (lf 1946378253)) (node (lf 9445602264933595545760) (lf 7305676339897124077576) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 127008828350631) (lf 981868290710913048)) (node (node (lf 15235063971) (lf 9371972910223507357750) (lf 15235063971) (lf 15235063971)) (node (lf 936859236700815496) (lf 828747003763834900) (lf 936859236700815496) (lf 936859236700815496)) (lf 1859795) (lf 1116992772475125814))) (node (node (node (lf 42334217805837) (lf 9150566928849641881624) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 9150611997831264501844) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 7305676356389798494246) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 117108525670547) (lf 109955995041832) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819194011) (lf 7305577260705321746440) (lf 12819194011) (lf 12819194011)) (lf 123710025195679) (lf 3391851)) (node (node (lf 846764701413179532) (lf 981894675969933364) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8338874188302428700867) (lf 8781505937789120135176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6912811049) (lf 1035913685531148316)) (node (node (lf 125355399856260) (lf 8265123235300205346880) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 7305703368091958116372) (lf 42336231399437) (lf 42336231399437)) (lf 2040055) (lf 1144024265575612488))))) (node (node (node (node (node (lf 286739) (lf 1117004867103031372) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 9372062987713613070400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871749) (lf 7305793440084505690132) (lf 130305886871749) (lf 130305886871749)) (lf 2023655)) (node (node (lf 112710479126669) (lf 1116976278525526040) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 1117009263874359380) (lf 12819226795) (lf 12819226795)) (node (lf 2023647) (lf 855785095410728998) (lf 2023647) (lf 2023647)) (lf 3277079)) (node (node (lf 7822122132367603810436) (lf 136347495333928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103366039781530) (lf 5682272789415183171592) (lf 103366039781530) (lf 103366039781530)) (lf 14967070879) (lf 3285391)) (node (node (lf 4228112411) (lf 1008918473160097844) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 7674737322161552801800) (lf 55530505183301) (lf 55530505183301)) (lf 8120999977) (lf 9328558120))) (node (node (node (lf 1597603) (lf 1026943869403299936) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 9150593976835685220424) (lf 2751766537) (lf 2751766537)) (node (lf 6375989319) (lf 7305793441184017317910) (lf 6375989319) (lf 6375989319)) (lf 1720444884563640382)) (node (node (lf 1433739) (lf 7379517370382741323804) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 9371972933313251541088) (lf 105564995960976) (lf 105564995960976)) (node (lf 2039961) (lf 7305766433879904206896) (lf 2039961) (lf 2039961)) (lf 3391789)) (node (node (lf 18143619768329) (lf 1117004865827602472) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292335) (lf 828747002958528520) (lf 12819292335) (lf 12819292335)) (lf 1153045214564843680) (lf 3187075)) (node (node (lf 53328528777241) (lf 1117018059967332404) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 6272586616372495335436) (lf 125908377182341) (lf 125908377182341)) (lf 7449960551) (lf 9329000488))) (node (node (node (lf 13221798021) (lf 1144040758518464614) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 9371900864724097204300) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912858317001) (lf 6494001599448057430048) (lf 114912858317001) (lf 114912858317001)) (lf 17249018081)) (node (node (lf 5436088337) (lf 8265060165114212745244) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 1103489670241091596) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107586635) (lf 8191246189211708604484) (lf 6107586635) (lf 6107586635)) (lf 3506497)) (node (node (lf 10671595675) (lf 1117019159478976552) (lf 10671595675) (lf 10671595675)) (node (lf 141300197744817) (lf 7674584199774221926408) (lf 141300197744817) (lf 141300197744817)) (lf 1099008066820260004) (lf 774702707851493400)) (node (node (lf 8264866511433774596240) (lf 954863183674900534) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 40136939708425) (lf 7305793435686459179020) (lf 40136939708425) (lf 40136939708425)) (lf 974899) (lf 126452897726516))) (node (node (node (lf 900803497552822404) (lf 9150449835259330035736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 8412697198885266473044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 6494001601647080685604) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 12013707411) (lf 9371954881531346681884) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184537) (lf 7305541231908302716936) (lf 136902151184537) (lf 136902151184537)) (lf 794653) (lf 3277151)) (node (node (lf 88521223397525) (lf 8412697176895033917484) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 7674638242969750470664) (lf 5033730115) (lf 5033730115)) (lf 1108012517094375590) (lf 1143997877296545816)) (node (node (lf 15235113123) (lf 8043681241621995257920) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 6272613642368306118676) (lf 113813212455107) (lf 113813212455107)) (lf 2007269) (lf 1116998270033264704)))) (node (node (node (node (lf 1204357) (lf 1035944471588290644) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 8412634141893413404744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 7010456384819777716246) (lf 114912724033677) (lf 114912724033677)) (lf 25233924214)) (node (node (lf 112711552835717) (lf 954848888546983964) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 9150593986731289870426) (lf 16040583343) (lf 16040583343)) (node (lf 14967005335) (lf 7305793449980110340134) (lf 14967005335) (lf 14967005335)) (lf 3195163)) (node (node (lf 954848893111279748) (lf 1035927976698888232) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1548445) (lf 6272568599774962565128) (lf 1548445) (lf 1548445)) (lf 1843297) (lf 3482023)) (node (node (lf 6375858207) (lf 981901273039798324) (lf 6375858207) (lf 6375858207)) (node (lf 125907571876035) (lf 8191264170624869285896) (lf 125907571876035) (lf 125907571876035)) (lf 598057) (lf 105562444922920))) (node (node (node (lf 2483101701) (lf 123154362876000) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1035937872572366920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 6125039693076896153626) (lf 16040730831) (lf 16040730831)) (lf 141304358887647)) (node (node (lf 1695879) (lf 7379562406379015110684) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 1144037459111002208) (lf 1499315) (lf 1499315)) (node (lf 16711852233) (lf 891820490707484740) (lf 16711852233) (lf 16711852233)) (lf 3375413)) (node (node (lf 10268893333) (lf 1035944469373550632) (lf 10268893333) (lf 10268893333)) (node (lf 17114325151) (lf 6125039683181291503624) (lf 17114325151) (lf 17114325151)) (lf 15504023779) (lf 3383707)) (node (node (lf 87046200935750735069642768) (lf 8043681236124437119030) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670170696942895236) (lf 6272613637970259607564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 110621361574202983892762670) (lf 900814492534374444))) (node (node (node (lf 319495) (lf 1144050654123114616) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 9150566957436944203852) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556881) (lf 7305676353091263610912) (lf 123709085556881) (lf 123709085556881)) (lf 3162371)) (node (node (lf 11879456909) (lf 8265096193911231774748) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1103490770692259866) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 8781650089261079969866) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 14698127515) (lf 7822320301741961707564) (lf 14698127515) (lf 14698127515)) (node (lf 106115557105825) (lf 7305658325498614562824) (lf 106115557105825) (lf 106115557105825)) (lf 1892455) (lf 819738704125280280)) (node (node (lf 8265006124671490523280) (lf 981884781439172662) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 5436416069) (lf 6493929535256949604372) (lf 5436416069) (lf 5436416069)) (lf 1666396739890462770) (lf 136348502523956))) (node (node (node (lf 352267) (lf 9150485864056349065240) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 9371927890719907987540) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 6494019616045590200356) (lf 1728659) (lf 1728659)) (lf 3260685)) (node (node (lf 1220629) (lf 9150620974244193681436) (lf 1220629) (lf 1220629)) (node (lf 136351858475160) (lf 5903624711100845686792) (lf 136351858475160) (lf 136351858475160)) (lf 1826911) (lf 3514795)) (node (node (lf 88521223348365) (lf 9150593961442522431532) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 909828288926007304) (lf 14161584323) (lf 14161584323)) (lf 8121016421) (lf 85771235524636)) (node (node (lf 55528357437477) (lf 7822338327135587500096) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 7305631310497920057364) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147495) (lf 1008916276754251848)))) (node (node (node (node (lf 1204359) (lf 1008926172358901850) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 8412670170690432434248) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 6493992586751244533782) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105581)) (node (node (lf 7527046280383705464964) (lf 1116978477548240924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 9150612001129799385178) (lf 4362477613) (lf 4362477613)) (node (lf 1745097) (lf 8781559997477323096102) (lf 1745097) (lf 1745097)) (lf 3244321)) (node (node (lf 10256632915856606773254) (lf 954873077803057192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 7305586267904576503816) (lf 1564735) (lf 1564735)) (lf 17248821471) (lf 3539315)) (node (node (lf 14966595743) (lf 1008926169741606964) (lf 14966595743) (lf 14966595743)) (node (lf 117111747322053) (lf 6124985642184786214924) (lf 117111747322053) (lf 117111747322053)) (lf 1630363545429098538) (lf 116557292929064))) (node (node (node (lf 10000343173) (lf 1144037459983581280) (lf 10000343173) (lf 10000343173)) (node (lf 11745452195) (lf 1144024264971468872) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 6493992588950267789338) (lf 14966972615) (lf 14966972615)) (lf 1153061708850118878)) (node (node (lf 7600842271574581133446) (lf 9150449837458353291292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 9372063007504822370404) (lf 1466515) (lf 1466515)) (node (lf 15101141145) (lf 999907981276201030) (lf 15101141145) (lf 15101141145)) (lf 3506485)) (node (node (lf 10805780629) (lf 1008926169741606952) (lf 10805780629) (lf 10805780629)) (node (lf 175926223028272) (lf 7305631303900850290696) (lf 175926223028272) (lf 175926223028272)) (lf 15504007331) (lf 3539327)) (node (node (lf 88521223381137) (lf 7822338321638029361206) (lf 88521223381137) (lf 88521223381137)) (node (lf 127007486189767) (lf 6494001588452941152268) (lf 127007486189767) (lf 127007486189767)) (lf 139654017630382) (lf 1116987274648551468))) (node (node (node (lf 1368199) (lf 918817891967893528) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 1008918473831350348) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 936849888300892192) (lf 941365585509941392) (lf 941365585509941392)) (lf 3350935)) (node (node (lf 11879587985) (lf 9150539909450900865052) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 5534653800828964536328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 120410617757850) (lf 3342663)) (node (node (lf 18143888236565) (lf 7822338316140471222316) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197630113) (lf 8781397851398063046664) (lf 141300197630113) (lf 141300197630113)) (lf 61029808136231) (lf 918817895927611416)) (node (node (lf 11208532131) (lf 9150593966940080570422) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 5903651739295679725588) (lf 114912455614661) (lf 114912455614661)) (lf 2023651) (lf 1035927978913873974))) (node (node (node (lf 1400971) (lf 8043735262827291246616) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 9150593983432754987092) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 7305703376888051138596) (lf 5704933445) (lf 5704933445)) (lf 3244303)) (node (node (lf 46732801187861) (lf 981879282806915112) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684976283) (lf 828743704423596040) (lf 12684976283) (lf 12684976283)) (lf 15101321435) (lf 3457381)) (node (node (lf 846764701413228692) (lf 1008906378532012084) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235342531) (lf 7305766411889671651336) (lf 15235342531) (lf 15235342531)) (lf 843817) (lf 954848891969896476)) (node (node (lf 125905692565637) (lf 8043735284817523802176) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 6494001592850987663380) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 1035937874786959432)))) (node (node (node (node (lf 1335435) (lf 1035947770123173978) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 8412697192288196706376) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 882806692101259286) (lf 6376005711) (lf 6376005711)) (lf 140753864851644)) (node (node (lf 1302673) (lf 900805692213329948) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 9372063002007264231514) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040033) (lf 8781541985277836836906) (lf 2040033) (lf 2040033)) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 1035937872303685672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575599) (lf 5903651732698609958920) (lf 12953575599) (lf 12953575599)) (lf 17248821457) (lf 3424633)) (node (node (lf 14966579351) (lf 1026943867054456884) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 7305577262904345001996) (lf 125907571875973) (lf 125907571875973)) (lf 15906676909) (lf 125353386082344))) (node (node (node (lf 11074117765) (lf 1117018061242564708) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8412670172889455689804) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 8781559990880253329434) (lf 5436465225) (lf 5436465225)) (lf 1148553160883421374)) (node (node (lf 5435957261) (lf 8265042150715703230492) (lf 5435957261) (lf 5435957261)) (node (lf 169328347742228) (lf 1103463281693196296) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 1071971072872398928) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 12416393353) (lf 123152416636968) (lf 12416393353) (lf 12416393353)) (node (lf 106115691421873) (lf 6272631650169745866760) (lf 106115691421873) (lf 106115691421873)) (lf 130307497681061) (lf 702645113813434392)) (node (node (lf 123705863938193) (lf 9371864823832450269238) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 882806691430170636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144045712428351662) (lf 116557561364532))) (node (node (node (lf 79790579942186610048679940) (lf 1116976278524985368) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 9150621000632472748108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 7674728328156437577760) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 1812111379) (lf 8412724189696705167388) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 6124949611188743929864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 745549) (lf 3260747)) (node (node (lf 18143888187405) (lf 8265096202707324796972) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933595480224) (lf 7453250292487068925960) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 135805726941383) (lf 1008889888475185176)) (node (node (lf 11476983971) (lf 9150620988537844842550) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7010456383720266088468) (lf 1663051) (lf 1663051)) (lf 1859763) (lf 900825487650652224))) (node (node (node (lf 80999653353768227677749252) (lf 8412724187497681911832) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 9371972926716181774420) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 8781415882289246978086) (lf 14295802005) (lf 14295802005)) (lf 3195157)) (node (node (lf 86321931657349) (lf 112155286732840) (lf 86321931657349) (lf 86321931657349)) (node (lf 12013887643) (lf 7453151213295266594824) (lf 12013887643) (lf 12013887643)) (lf 17114603743) (lf 3441003)) (node (node (lf 2214846491) (lf 1008916274136809524) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 7305793433487435923464) (lf 1613893) (lf 1613893)) (lf 991333) (lf 1116978478555529244)) (node (node (lf 1026915284114751620) (lf 8412697187890150195264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 909828289731313684) (lf 44535388872717) (lf 44535388872717)) (lf 16712130743) (lf 954875280248963148))))))
set_option maxRecDepth 524288 in
private def p21486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61e0c38c0f031a30ea0c3c18b030e063c60841898312061c612442d832e03642164d6d8bce07f26b5c26f066a19ec1b0831a9ad310bc2dc4d678a06359623584d09ac7168420b4d61814602842dd4d5f83160b0c0894d2988d613dc268437781ae0ddc6944d5d8a46187a2afc09102f115662ac855f0bc50dde68b816f007a096c08785e9069d0dd61bb83750bc50d3e1ab834f0c3d146e28d81cc86970d2c30f412d8c06190c27f863a81c7010c071812d0209355e198830f1aad356e32286389ab30d1c30f4d57855e0c1a0e7c1a1051e073a6aac3db00cd354e15c8d0f0d820cda6a8c34505e5353e1a2861e822b04543304d27851e16f2692c1db03f1346600c81f88e5f179417644398ca21aba131c439016d097e131861d04bd1cae28784bc822b1a0408a472981a2103c04b47278cda1a1469a472186e20dbc2f14717851e18c419847158c86180c27f86368e2319843408d348e1f0ae416286b30d5d1c1e06c8454822f1a1c08b425d807a05bc12e42dd8c160b7a16ac2d50bb60b72380c06b1a31080602782008deb09e469243b38846349a08ac1810229017e025805e828701b40a1408380d6020a117c06f045d0516036814480a301441d9407f80d601fa1f2c07107c90ed602883b48417013c1054117809a045a089c04d02250f8e03883e2810301ac040423180de08c2377c7210e291b6639086f48d4f1cac35342098e4e0822327c7270c9d1b2e39386d88d931b2c36446b98d961ae2356c6cb0d591bb637786ec8df71c3c38046f78e1e1bda328c72f0ca11bae39786fa8d7f1afc37546e78e0e1b9a004c7290011173e38b85ce8ca31c442e740098ca20022327c64f00111b6e02786da9a9305fc6a44cfd80ee33f267cc07719f133de2f28cf6812f01cc04b45478bce151a107c057041d0fbe03c83ee87e701e41f9421580ae0852109c0570425084602b8210847301dc11c43bf80b20efa08fc055023d018e0298062812b01cc04a409380e6024a2a2c5e70a8915362f3854c8a93179c2a4454b8bce152a240c5e90901019602980648c271794309415380ea054a09dc03b0275335602b8cd49a9b190c30f4d4b8b3a187a6a4c06d01be055c0a14d47881e115a355c70f0d5534c60618d3084bb033403980950126071412e85a10622098212ec0cd00e6025404981c7038a168412e83d888a3192c18884509a5b065c28c81c68dd3143435ec46b09ad0d8637486bc86b30d8430c83588cf310dc2b540998cf20262216c42d016d346669680828db709cc68c46cf8d9e1ca436d43f180f20fc21fac07907e934960c3806d1a49351621d8d43851a16ea103c2c3040d349607082c30ca5347e05182a68e271994350469b851e16ea33ec52108b519d633e8098822b012c0938114835b049c0d642098cea0262100c2010411199e39587130b9d00be0258219005e017a103c04b0cce1ba434d8207000e000c68f46678096199c3448d248e3308ec14f46a38dd21a8a366c7190d9935060ec82648daf1afc36b4d2d9a5a026269fc03f04a234f60ec81f89a770d0416f422d80de08b2358c72b0d6106b602580c1030206b408986850d2d19c635186e90ce134be03980cf04ae34ba69cc6c30e3f1c8438f467b8cf6026269bc2bb0d721b2c392860e9a2f033468b469d8e4e1a72332c7190cc934c6027821d1a6134d602681148ca701343294d3381b214840e64133806e04ca698c02d00bd1ac635882b88cd71ca43354d2f807e024a34cc6990d3f1ca434f436383820d8a695c04f1a5534b633a87270cd1195e36b80990cae19f233bc67701311b4638c86d09a5707541044d2982de0712693c3690769349602f800102251a1638c86848ca7026433b86530d0a045a68bc07302de345a340c7270d01348e02b82cb041d1a46383869080c3014c030468f8e521a3a36fc6910e0e1b7a690c0990cee194c34281149a3f044c02f86810e4e198233fc7290cfd1dae0ac876a8cab195434d4d1d99da124a68dc7310dfb1cac37e42018d36026432a867a83f707ec00882009a3307541034d17807a024a386c0570516075c107406780a6019a32dc65b0e1933ee009802703f1035601d80d483c307840f185e28e5b0c4c67d465f8cbe1cb268ac11b05b5344e04384189a231c74687c72b0d61197e32f871b0c1d34360ee80289a1717d431446bb83560ce2359c72f0d75196635983390cb21b0a684c72d0e5e1aba683c2ad0575341626d89668e2b1c542e7468d8bf218e232ec65d0d19340e1818305056a08e2680c7210d6533fe04381bf02f133f60f38289047133ee0de808702f133e6142823888bb16741d0841288a7114c051845c99ef19043094cf58bea0c641624cf3801e00941d541db83b607641834cf186060c1c03b81d9050e08e2677c323060533b603c843106e60fd2675c30d060d33a63228ce78622187a099c05301a604cc03146878e0e1a1a672c0a9015e00a20eec1db03ba178a0e7c43b016d04ee069805302760f6c03141c9839e027c0e44ce3885a116a670c0d706a20a9a292c5250c3d337e216845b013e14321ecc64b0c3d035602980d507b2019266ec3150c3d336e189861e8de71cac37945d38ba611462d0861e8897112c22880b699b31cbc3964cd78be2183a234c46708d200a266ac1df050a0852669c29704891106220844514b1) (ReplayFast.packedGroup 6 0x642ce85a103fd369e18a8da69c43053c0bb4d559a1e0aea642c7ef0ea606ac3ef4bd5824e04a45ea476187a6317a192c4a70bf2128c19287910ec21f8424c87e298330f3461447e38f0a1d0c02c801700161e5c08580f5079a302a3f0c79100b2015c029801b00162e1c5a983c50aaa2e0424c87a30d260eba3b0c4a308351d462aa8af2864b0c9425384a30ea20b8c2fc80af013a1d8422d874f80b2015c029800b00321d3c0fe86930fc22e1c5a985550b1e1fd23f0c05700aa01743e987f5040a30641148127190a0d445a347618bf21d4c20d87608ea317e4057809d1aaa1f8c3a887e108b61d4c3b0c7611c3b016402b83cd0442324a3b0c05900ae014c5c38b530aaa16243b186930ec11f8602c805700a606ac3f7805d08362e1c70e8b528ea302bc04e87df0ea2017422d805900ae014c5c387e116a5387e10f8b408fc702ac04e81cd015e116c5a347e18aaa16243f186930fc138762aa858910561a4c4134d55815602740e6805900a61d0c3ce87910f1a06ac20d8b39079a3192651cb2f043e2cc2645c0ad013a0a9a596c05700a6311c597821b1659311e1108229188d1db6191830b06bd1d2e3b6874a98d7015c0298be504422bba630c05700aa0cac624c2af05bd2d1e02b805316720884626474f80ae014c3a78c6b04422d1a3a7c05700a6086c1138b52864b128c25380af013a015c02a845b0e9e0c94624479f815602740e6879f0e851e2610e821918e51d3e057809d00ae0154029845b1842322c5b88c49064632b4161874f0f1201743e94c4980a62dc402b8c8b015a02ac04e81cd054e1b74651821d0e851e7e00d800b075e016402b879d0f221e5c3cf87a30f1a0e240d58c611892155c62e46dd80aa014c6108b71024e315a366c4e30eb11a4e02c80570d2314bc2b3466f801600640fe441b815e027422d4325864a0b52100c26d04010efe1868302806b00d40658062807700ec6aa438d88360fe41f1838d0d9a1b72135cce5077d050e05980a302620732003c1e1041d000611f866f02860004003826a8cdf1a4c34886a30cde08b4001807e8ce33094049426b84d619c270dc46d06f6178a105c273041538661f48d669c2f10d41bd83ee9c2b1bac3574da9861636a23a5c73f0eb203dc3a5476d9c2a1db407a87769c2b03cc07887bc99cf0c2c30f46e58c0218da371c4630b9b182c2f145c98c96339a23dc03700cd0ec61c483b108f617242e6853d17da0aea1d8c6e30dca1bdc35c83b09c2711ac2688d9d092538460ca8d209c1f165468d86249c1b18740bc8177007a025a705c52f0a89365e2a38545008e365a704c5a70a5a1652703c3150b4202441324e05871e0e7c0144e03908a15dc3d54e018bf637fe32486129bfb343c15e4ca1983a32041618ca09bf701e403a84d49bf3029c6fbc01f041d37d607a8d369be70c5c0964df1862237be2f3859f0c3d2ea6039807704ca097c2cf8ba897db1bdc35a4baf80e601d40bd4779862601cc03a87788f8b1f140f681f30f411f163c381ef0f892e9e03c807509f613523dfc077174e1efc0ac815b17cd1efe5d3807300ee2e640ab8bae8ef307040bc476f80e600740068075021605ea3adc07900ea37ba3a6c76f0ef21d3407b875a8ef303cc07887be8edf1d043b780f50ef12fa65f28aef17960b0c10e8bed06822fa26f7c46509ad35b60dc82ee9863160c3d547818f0213844124c2f854e097a5d2c07300ea30bc5ec815f17492f6e1888073001a01dc00f8ce91ada099a5d3c07300ee01d45d38c3102be2f6a6f6c2651867029c04d82a6976314bc2f14ba9801a007c0fe4b9d97522e745f6815b17612ea65d48c329bd7116c20a4de980f201d435e4de780e601d40dd81789bcb01cc03a817897bf029c04d82a297532f7c0af8ba8973b055c0ac8b9c9bc70a140ef82109bc3010404b41e583ca079c2f146158c32185415a8ddf8bc6079c183467b80de09ac33d4ddd83ae08426edcd9b062a0252327c04f03a2193a6ecc0bd018a2b6a6ebc5f30c4d37560ca80b69ba7101c30f4dd181ae373e0cb80b69b9b09f41514dcb8a5614f26e4cd21016e01d418348039b921fa41c488029b930e2c1c287f09b8f04f41744dc589960f8a338c23f0ce1370e021810a8ce301fc338822c9b8302840e64d2180ee0a1c05b404d809a3482389c713045936fe11f8dbd83aa08b26ddc0470051074e0e98241045936e632186369b6f14d430485e29b3b10c46ce4db58b2e36ce18b822b060136c617d8d569b5f125424e83aa9b5b096c154c0cf012d0a8615480a1054136ae68086c29b530c7415783009b4f02440be49039206241c2c189a6920716342bf8902821f192430f4109821e003c0844da58b52189a6d1c5dd0a89368637d85989b3f0a1c1984d9d86e60efa1d8c2bd0b9614f21d4c3a900260ec26cdc0d1012d366602084091b2f0db41d54d958122364e0a7817a9b230e842404d8f8c16124a6c6c60b05b1362e2ee85470a8a011c1b783aa9b130e842a545998b5216626c3c1c106b9361618b83029b0714cc0144d818bce352a6bfc103090135f62998531005135ee23284d09af3053c6bbc46b09a535d6186861e9a7334e419c4d73837e06d405b4d7188ca35be0a784d2987717a4612c30f0c3d304638f86fe981f14ac2cd418f886a16e20c4c00f03f1061e0c381850311)) (q (ReplayFast.packedGroup 6 0x1f4186874681c3014c02c8afd00aa2f4c0c6805717f201241fb8401081e30245cf8071084603845f0805300b22bf4060805517a6015c5fc80ad013a0124185830d05ea0a946018bfd058635aa070c12701820382089cbdd02260f04688841b09421e7a5eec1130782006c0058d11075610040298203015e027402a8bff08b614840a087e31a5238ac3ae84cb17b9344608983c11a2134ae290841a9a2302bc04e849508b5044e02981131a220f345b84d118792044e02c8cb500a6016471c40e181c2044a65bcd1105752e0e00b800b062a04120e9c27303a52e061398d2a878f02bc04e83c69607062c1034171826a005c00581710209082604e800b0411080610b8200881b006c00585e90bce0eba1e3c40d08ad080e1018b0300b2014c1e38b810a2a2dcc5c48139078a39145c14b8196060f1c5c08cb69c4302b404e82a2998f053c15783029703014c1e483c51702390c5b84c618c0a318265bc3c704062c0c029805916da0f4609c8e48878f080c5818cc7092a0f1c1e8837f00b2388428a8e3d196d388602c8017001638fc7104cc784062c0c02c8cc70a2a392c09c83d5079a32d2725cb030406392624a879e9c8f006c00583af0b3a0eaa722c47f0f3d390e23f8e3c998f016400b800b079a331c65b8e4188fe38fe09c810a9c7b04e43cf4e3b8c163122101c203064a162c4184e3987aa2db271bc71d1a1e341a606c2c31981302e605805900a60f5457e4b03960601640298afd181a0f546054e3589ba1d72606c05916063034719c51518692c0e1e68b029c5702bc055809d002e054c1878d4702f9044e0ac81129607014c7158b029c63116c5804e2b80a638c428a8e2a9c63014c61a8e2b98262c02101c0530a1e11141018e2b186a2c02715c50f040611141e080af013a01640298e2b08b62e1a3d1c8430b221e8a717c7430b221d92715c203078202bc04e845b1c5538b62978546907315e42c288389c57014c2228b7107820c9460d8e23878a2e022b4c31305e5080e2b48203088a0f041e683d3064a02bc04e80591836116c6624569879a15a2629cd0f057d1b3e36783b48ad311141e080af013a016462945658ad2175c2b24c5388b6302a602c0ab013a301260fcc1f024e314a710ccb51b230f1c6594203888a0f041e68202986b0f0420d420982e6024a101c0af013a016422d8cb4822701ac01580810cda19a433286850412017c101811297572eac61a815b17652eae0af81571755354e02c8055182a04945f74cf788c63642635c6070d25317e2f6862484b3096414f4c4d8b42024420c4c1b827211fc25e4c05827a0732367c6cf07c52c7e358871c95b7301456d815b163d30160af815715b12f56055809d024207343f1478597a22db2192c785064a2f5425184991809306602c805307922db2609c05900a6304a602c0ab013a04840e6805900a6005c005810b180a0f545f48bfb0246304e1e48afc980b005c090800b021602ac04e81cd190a1fac3dd879101ea31aa5fdc05900aa014c1e48b1697d3016402983c9166d2f561928bd517d12fc62fc8cf697d3129c5f44beb861e38825f4c4a30ea52cb625d810a8f0b129c3c2832509462cb43a94bd5894e2cb23f1c05500a61f8a5e8c3cb07a232ba3c2cb4709461e125e6c59f19d12d1e2ff82e31bfd1e161928b4707920f542c7805300b2048400b800b0f0a1264085879701ea2bf25bdc5fd0c252d1e3e98b7b0242015c02a8017001617f424c87eb0f76042c07a8b4717992dee090805700aa014c00b800b0bfa12646ff87eb0f221eec08580f5168e2bcc114812717ee0d445f44b478f761e44029800b003208143fa86930fe207f40f8822115e12cb6222875e8faf0ab46a947d589b6202221cc43905711d3e27187d48dbb2fb415c46cd8b7615a2192c05500a60c94366812109461f5c24c86dd16761d3c3cf87e38ec21f8c57b805500a6200e0918b128fc701543b0805316651d863b0812702522f423b0cbeb024a304a3a7c3250d9a128c05787d7090e126436e809d02422cec3cf845b00aa014c3a7876116722c6c0918b008f3f005c005810a8ec301645ea8c65168e2dea36ec499090e17943f186dd0c22106c3a787610f3e187a3b0c12100b2015c00d800b07562cb45ea8c6518be31343b085550fd61fd4349880297ab048402c8055024e30646424b2d80b2014c596479f824202bc056805900ae014c00d800b0b3a0ebc2dd85690f3e2cb659c8b8717020f14642479f815a02742d082a50b3a048402a80170016042c711879f17aa2cb23f1c0ab0932121c090809d002e002c0e6841b0e9e1f8c0858c008fc701540298b710fc30494610474f82420b8c3a787e10fc61e423ebc4990fad2cee055809d039a0c4c0e347d789461f5c20d8cbc8dbb02bc04e845b0db91f5e25186cd0bfa016402a84930bba015c2b387d716762fea5bdc3cd0f212cee09080170016042c59d8e2b024a049c5f84b3b80aa014c58e8c1b16751f5e5fd81210156027402c8053002e002c0e6834305c6042c6028b8916f61f5a602c0591c5604946028c0d05861f5e2aa87d69c57016402a8c2b079a08843c84c1b82462c0a5bdc05500a62c741618b7a97f7048402b805500a6005c0058b55183604940858bfa8d9b129c3af84990d9938a62d586249c4f0c646858e25866e1b2439b4e238016) (q (ReplayFast.packedGroup 6 0x8ec1258115189d06b6056809d00b20d0417e8c4f0e32045602b80591896075413980b9045a1a8402fc6650442017a063c0e100b201540608c1501ba015c62580ef0132354c698826d0cc21a743408d5f18b6031c08a8bb317560bf46df8c4e822b038404c80c100b2031c0aa809d001602541ea83d318ca103c62e40c780b2015460a80dd01de354c02b8c4b1a621984331867f0cd6030c01683c1009203e423a83d518ca031c62e8385070602043398bb3189e34fc622864f00e21cec2028c62818f016400d800b07560fdc20780811765030606380c10229060e1ea8c28822b0264070812900b2015c02a825d192630a465480dd0229030612e80c1018e0264070805900ae015465a8c93185203746458333068230340d640c1818e026407081290182027402c805700aa002c0aa815f02ae09746498c29179230f40c080930476060c697824d18f6327401781d104e61c4a0c1c05500b230a402b8c931952060c698821d040e1984660869d05fa36f464e425d87aa026208ac1151a61060e02c826d04f209cc65382fd193505b604e800b02da0972063c0c70302015402c81831c6630aa063c3c1015e027422d809901c204a4060802d018e1a5c332858f00bd06c60058d18835f0d2c14f40c78a1e02640708129018202b404e8059035e06c40af8333018e2eac1a6830d05ea2f1419a829f17750d3602c80e10132031c0af83c1069a0f1c1e98bc6869b016456482598a3e187a063c15702aa02ac04e8017001602542028377018e34a40a940c780b20f0456784028133016402980e1078202b404e8055158a2db458b80dd069a2cdc09181811a6a1a1434b8099018e2e1c1e880bb018a2b9c5b2840315e60d2c12c43d18a1e014c02c8055162e06040918ac5035e0f440af840315cd031e287805300b2015458b818101ba048c69a86850d2e1a2c35f8ac50156027400b800b018e06bc1e8815502be055c5738b29012a024c0a985a1097e187c28b8b89083e13ca04cc05300b2015458b80e116da0d3459b818101ba048c69a86850d2e0f0420d8b87018e11140d7815502be2b9c063805300b2015458b818101ba048c69a868700ae2d3c04e80490016024c11d867516ba0934222843f16ca1cf413680988ceb014c02c8055162e060406e81231a6a1a0c34f8057169e09cc6de456982be15a2339c06f03aa0022329c0310ad302ec040434d80b2014c02a8b1701ba0f041a6856908362e1a2b4cc0500a6016402a8b1706862ddc0c58057169e0d445b2826d058615a4064843f0ca61bd40358b2902d22b9a1a6c05900a604f42908055162e0d3406e856903820bca2b4c13d00ae01640298b4f00aa2c5c055809d1a5a07140e38b8906a20d0c290818d16ca2ddc5c3826d01920b0c20f86531c761ce21a6c05300b2148c56283c10156027425582031c8e187c1a6830f03890f46029805900aa2c5c0c080dd00ae2d3c1e881af0d2e1a54342868f1abe2ddc17a8d4916510f4602c805302be2b9c1bbc09d0016055412ec30d012505c62ee848081c30f04057809d02e2116c0704209897a044e231848081c30384089820380b2014c0b9c75716fe0f3c5c341718226038410180ad0156016402a8053009200641e8817304121d1c1bb8b7f166e2c5c57e813d0a4205c40c68b8704ba107c5738033017e0ffc6708b6504da1c0411d823f04722d721bbc053078a2cd4290875684bb0ddc68b825504b908260b9811301c201640298b6d16d62ccc1e1852116e105ce1e8850f0226038410183c100b2014c0c1820915862bdc5b68b6b084e0f0c1b28b7109ea15a4572840302e61b9a2b4c673015e0274029804900d602ec019867504f209cc22b8b6916b60fdc040815905fa2c9a27ac05300b22db421380af015a1b5c35f83b509ea153c2ab86210b7a2dd2104c3d102260384101805900a61d1c5758b7f04122bf2201c51f15e6187a104c13900b2014c1e083cf170e147c2018ae715e6187c5c182088807014c02c83cf170e147c09c8183078202ec01984030ad2187a201c0af015a027402c80530092006422b83f70b42100c11c8b8516ba108c1398701047e0a8c5b24aeb892a2baa579c0af013a104422b4aeb81c2044c0298e3d078a2bea55fc05900ae181c2b347578792388a3a3c053002e002c2f48e3f157d1d0e02a8053078a2c522b4c6e70ad21e7a1e8c11300ae014c5a683d115e5044e1e981128dcf005c005810d095a04122b4c4ab0ad105c60b88d5c82270f340708059022619de1ea8cc482270f04057809d08b6016407083cd195e301c09c8057191e0154613852118ba049c110874281c3038408983cd00a60f0400d800b075611fc057809d18262c0413dcdaf08a9044e08980170016390413d43b380aa014c0c1818d161109ee10180e10eae2f4c57583cd031a143c21380af015a015c029804916022bcc3a38401081e14842aa8aff15aa2bbc1d980bb0da61b44373867709ea09ec31085bb16092bae02a8053079a2baa5e9c75701c20f041e68bd297bb322c1a5c35306952f4e02980af013a38c23abc3c901c11d1e035807115aa102457f40e180b203846058e4302251cfe02c80550bba175c24940e18226080c1e08c351c860164029840d078e147c30f8521013a015400d800b15fa2f4c5f7812701c2376c1d58b9f095a12ac3ab85690e7e) (ReplayFast.packedGroup 6 0x2aa4556857b127d103600981fc880f0a7413441d18c8a0742087c5e5021d101605881cc880707642a5439b87361062200ce3719ad0f8e65b8cd687a316642d486fb0e6a189a1e5cd3919ad0f261d281f70a950f1e2d58dd6878b0e9420c43b380121eea1c6cda114fd0e0e2fe85e2870309f4153437780121dca1b2c0090fd5074631e863b0c020742137c5f90c750006137800086c30d9c1c642098bbe08221aac3cd0ead0d462f486e2869b0c3c6ca407f833a01fa061c0c31bb10d2e18c8d0a866b0c2c67742f78c821a32139c27305ee025a18dc3f107de11941b6848085ef00440098239016a0fba13dc14f09a909e60a784d30bc20c1a139c0a1014608e401383ee84db10ec14480b684bb176c180422d8382149a10ec1d7041d086615782d68427008c00781fc8417180c6ad420986060c241868cfc840f075c10942039822183a100c5df0acd07562f082da83a310d414485b88363075410541af8a0a35da0d6c6430c7506361c58dca822b160408a418b8b0215d42c58ab28303060451985a7146d06062d585a9145d05b6304852f0ac105160a2815f8ae6163448f4145924215dc5184117822a28b42c6891c822b163c2c5894481f315b42c0857f1461038651685731451037e23284d281bb178c39080c78a6e00a2060c33106160c1a04cc1df19f101fe21984cd0a1901b63038560809b16d405a85b6806306e4189864506b9002600483cd00a6013402a8031186a0302018c009079a01fc28a852100aa014c026800901c20f045608b09163a0ecc0638259013201b40188ad68133109c02a8053013a002c04c8ddb02da2c541fb8405160e0d9458c80df02ae132c1f186df028900c602a8053009a01fc5608009018e09642908515163a0ecc58480bb061a014c026805500ae2c340048555084e2b0401880ad013a06c4585815f035e2c42063c3c1078e1d0a03fc04d00fe015402980c197f62c6a026c07f01820134070800900a6031c09180dd022a148407c41158182080a06ec0ef078208241e0805309320c943ab84ef087a1cfc55f81ac818f030400480c70782014c20d8756818f01342c5849f0ec9030608a83c1009a00c400480e1015e027402b8053030206340928201093203040638b2f1672155442188390742125422a40c78782015c0298d2b16a615543d140c1824a0f0410080dd00a6153c0638219078e030459c8b8d08420da424a805700a62d4c6028343076a2de4369818b0586045a063c0af013a014c0e880c7040d08661e0840d024a080430f80af013a014c24a8b3b040f116c59c42018036002c1d78c6b0359074628f8523167106b602b8053035a15545a98d2b165d06b640780f50f8d06360c68499031a01343ac849f09c61d7a0c6c04d1c5d060602680e1024638bc0c0850f0a220c920c0c0e1024601343af849f01c2048c026875f0782060406e80090036002c3b28495075e1d6469a868b0d7e06b40c6842709ba13ca0d6c5eb0bde1a4c3b1418d8782013407081230eca12543ac801b00160ebc004805900ae183c38d8cd9031a1d9c31285a50aca15443b1418d80aa180c27f86931c2638d20c1c65f0c49057e0e88200822b0f2400440c786aa3012060c0af0036101c1f7407186960bca026c00901c200c403f804d0792030409e812101ba015c0298b8d16a62ce42108369030234d434586d70aaa0ed2026c1150782006c005804d00d7126c1d5404d878204542068031080e2f7408a84090782031c03f800900a6013403583c915d1013608a83c1018e01fc018813d00a601345f48b38809b045420483f70782031c03f812101c20374004805700a601c45748adf15c6107402640718302048407080dd00e1031e20080c680e3057c3938652809b0604026406f83f2152a036c06d00d601bc029807115b20bdc570407180da01c404e8053001605b46ed84051655045603f80c1040503e61e28b34818f02bc04e801b0016115425683aa81830f04250841a809b09b4062804c8093178416f403181c203bc01887e300a600241e0805500922c4c1e58d2b0fc10126029803101c2049407787e3078234ac024403180a601fc018804998322dc2018c05300aa01fc5898057169a00240188b6b06ca030434580491666060461a850f0a2a13d45b940c1878234ac029807f01c2015458980dd1666060469a4031878202bc04e845b01820fdc070805300fe0f0404c8ae50062015458980dd0a422ccc0c087270ad103061e080af013a006c005827a813302bc04e8d4680ff0f34004402d8692339a004c09900b200b400483c1015e02741ea867d196900b61e080e101320024695802d00b2015c03f812501ba03041a18c050a320f546498ca9199a34c40c68710818301fc02c805707aa38746498ca9198209b40618b0280ff016402a818280bf0a5c19d4049878234aa017c3d30ced00b61a88c8a801302640708059018231540638c510012388412d805915a22f72004c05900aa305406e8057189603bc6a9802d0782012400d800b176601ac05c811500be19b403f808104760fdc0d88c45005e074433180090cfe0e0407c8c5d08ea0eaa02fc059176602e402b8c4b01de354c016805e822b01645d980b900aa305406e8057189603bc6a9802d015a02745d581ad18b6062c13c82c31abe081c344821906c2311418d8333053e)))) (q (q (ReplayFast.packedGroup 6 0xabc1958300913713a452b482f83da1c9a0c7cd7907e5024e049818f105e138c27388d4905f063c0498a7509d6238a0c7cd79031d1b7e53589e31501063e049818f072f138c26d8a6a831f28cc53a409381260e5c417818f1ae20744273889b11d222d40f982970afe23c4320826f0da60c5c3eb88ac831f024c1cb882f08ca1b7c2f4818f07420db41d383ef19ca0ad42998684831f35c44648d710b3a063c273859d11da23c2417c1d1105e2bec4b6482f9ae2238c41783a111e520be6b888e3105e23ce2768a56905f16740c78aad0a8a14bc2b98aa888eb19246734397812635c41cb88ab09ce12644784397812635c4232882f15f623cc464839708e923ce24084e701de183458188f2905f024c6b886df105e2cec464c4e709ca2322417c07907d620bc27383a10b3a23b6705857311d920be1d0859d105e280c0148acf0a99280e1d0859d0a6615124eac4db153925b64b68aad1546280c320826f03e60a5c36983170fae2752049c093155e136c5154aaf812622aa515c4991539278e27884f4831f382c0c748ab89322ab239dc6410e75063e32085f904de18dc196818e88eb15fc2c58a2a81272abc049847483a30c2c0e88645115519c62f685f113c511d626d857f152910a614b81f30fad0f9e1d084810b3a006c2ef853306f62a441fa80e5016610a4585815281272abc526859d07422db41d0859d085210641f380a3003617a403c8463090203bc01e84750ce2024c07e816b0c2a00a2557caaf15f715fc5514aaf951a2da45a9859d155e0fd4013801306f607e46c44aaf8b3a17a46738645155e17b41d080b5014610a4201841916f217742408afb007a024a5bcc3a116ef16742a24b69951a2d4c2ce83a116ee2da421a8b6c96ef0e842ce842916db0fd41bd854496d30e842ce8a8d0c1a17a420c8b6d07ea0dec2a584e116d2344c4714b6d8742167430685e9016a028c2018b691b1217742978aa909c217bc57d88e296d301ec4b68a03052e07ac01f82490ce21aa43268d010b6e1c9c4ea4a4d89ca136c5264b5389be295a59dca5709da238a581c8e911362c0c4784a4b89ca136c52548f983e607c447c4b399672137c26d8a5896732a3c2728a4e966f0bbc1ae4b3593a2280418c8a9e8a6f182429b85e2965f2a5c26d8aa4965707cc0f888fa963f2c7c54784e111c92c7e26d84e711b92c5e04c8300960317742ec8b00962705ac67b4b0d87461062585c0790d0600a41b6841902d61202548c30706060a1c11c49999332136c4cf4a519522136c2728a5096130ab469b4b0593a6136c4e64b038bda07cc3464a9194b6137c54849fd93e227cc26f89fc93e3136c27289f091ef07cc47b468b890203bc307868b0e392c06106856a95ff183c240871d15fb03bc6aa4afb861e1204077816b0c1e0c1c38e82ab1aa92bce157835095b3340436c82bd15b214f2575c045075911d62eb85eb1b12183c0f5847495cb1f7c6e54ad986fe03bc2404ad1855e0c9c18046758cea232c27288e48ceb13b42738a588a230c6466b86750e36144466c8d0a81bb182406e4acf88ca2b26023804309011c662d687191a36375a561c5e5055e17fc2f14403880608e2560c9c109b6270a467c95d09b6257a466c8cd09b6138446748cd94ca139c46643cb83460f2a101c5ed14d2080c38c4abf855e0c22524c3190fad1cf6148873c946f1c6468d8a2885270a4c3eb48db89d6236a201c533080528ce26e84e31519236e26e84e311b528be1078566945316b42f98624923f137427484e31491247626e84e31521231e05a8027047123161028c6c91570c8c12e42e3855e36a418e85ff05c6026416b483989c622aa3f7c1eb0fc11fae0d782f50c751a2e68786fd0d160aea3f0c54d0a8e0e946c147df97da0afa3e3ce250cc11e8e18786df07d2053c13c84d30bba178467883030a960a1c20483a5047205e432980191c211dce2ef8cf0899f133c2f147678c162ec223bc52b055a17d439386b50d5e1bdc32884771b951d7e0f9869f8d3e335a3abc1f30e8f0ab43a1cb1f0c1d11e6307871d0de6343c6e58479057d194e04381790ca605ea39ec1a306751cee2fc86368e7307cc393c2ad057109e618782788e3314b42d685948e270c2c157831d06051c4602a84928e031c0438888c509ca233a388c4e709da28f2380c4e909c613ac46346f5807e0252373c8d709da2912372c5ad1555166e70a859a8dc72f8c5f9815917451b7e239815109a50cd62ed83348daf10a41f746d38656181431d443186e610c41f7425d84ba18ea35fc9c1063229ba350c0090fdd1a7e1568b1e8d2f14bc34ac6070bc51a3e214845a8d1b11d4307468b8b96166a344c0fd00511a1e1fa842908311a1630185e28d070e8c6bf46818c8209ba33fc0090ff919f600487f88cef00243ef467586320f2a339c0b3023d19b60128013021519ae2c6892a8ccb27ec4fb864709b627e2226c44d016d193e07a82ba8037006c32746478bca191c30f46638a2e2682330c5f50632189a329c1b70215193e05783f48b6f0cac2db463f8c861b922dbc6050c7d16d60f381d90a8d15a61cc8e0a8a3f036422d41d18646074228bc4db133913ce29784f289eb17cc71444f38bf61582266cd01057d11d6629871c88ab00a415b843f88de178a20fc5dd09251076237811d1b1d106e6d5833a881f) (ReplayFast.packedGroup 6 0x118c301868b0d1202740558de1039a11fc0be47c7813602940e68de48d130c3c26280290d0f052c54844c5856a0adc0144375821e25b41ba44898c060c3c3228323166e059c182807711e50dd6231848101de043c24c83750912131434482ad0d0d0f9e182830300ee176c479437586ea043c332862d08c61204345859d061e0f9c0b589b887cf167420b83e70a890dd608784c50bce118c24080ef01fa0404081887106ea17e4340873b0cfe1a2c18b832d1382178c15589f10576343c360833903561f1a1bac30f021e21c4231848101de122426283750c061a2c54882ab0d1119ce67683f10ce6124a344c2bb0d721c9459c8cd70d0d0dd623184810206040407e810f0912179c03a8147023e180c249868b00b200a4344837505f618ec30b854493970c8c1ae487188c6120408080fd021e1224187859d0c061a2c43889b99522177c2a24871828e05ac08f8d1d082d1f1e27284db10e11ab60bb817b019a0732343c4e509b626e22dbc687082d122618782af06560c0424482390a662bca244c32b055e0c044648289091216da262c10f12da1314231848102061ab43e3427d84fa08e24e0c5310a5e33942dc46ad898a043c2ce86650c8220cc41886ac937f08ac18244c5821e13144b6c5051ae123ce32283231a060c1441ac2890c711316187810f08c620d424488c9098a118c24b86a111e520d62318497021e0c3c2f388350d421314479c48102060c3c2ce854507ce1a24039841691930abc1958605162e0b7a262c48101de13141f188c8906b0abc2db832b0c0a1afe1808cfd0bc519fe32283230c75131615688c8821f0c3c08784650eb635c40a784d70866231c24c8481090e125c07780fd02061a2c54882ab055e131435f867f109a00a41f584e514c519fe3ad867f00520fac27283e3137d1afe55883e313b113160878465029e135c6b88433118e1204081830f0eb6121c3458a91055e0aac07e80ef092e12642778835098a19f401483eb11e616a427286bf137923ce2728a60898b2a4415584c4906b043c6b88465029e135c219830f118e126441a48c7874220de1b683ee906b13bc240848701de1a2c54882ab055e131455689d70b521afe2fa86250993342415d44c58bda34da22ec5a918bd043e08784c508ba1324528468b8bce0ad429985e28993043c262845d092e132426d88350f8d132626484c5021e117446386bf0f8d13262628499021e11745268aad0d162a3222ec45d092e337a262c4c9098a20dc26d84e50742126452748ed893621f241bc4c9073a0e8426284db106b139441a47198a5a16b46da8dd6899320dc26487c70932043c2ce8417011a01cc18788230d121c646c4816b1a4920de26d84c48993131426484db09ca125c41ac58b1415207e0de835e8e87182c10c44c9821e13142ce8417011a136c03985730a8a14bc40f8688898b131426483a114a1132626284c909322ac2264c10f14a2183441a88370b3a199420b864d011a132434489d91b120ab42f881eb0e85131626288c7918e126454748d59c4a189a463c4970b162872356c5450d13177429985310d121202262c4c50d5a1afc1d087c6915707b415c47ef8a6614bc13544c58d5a1afc08784c50f8f126459c44c588ba167420b80d10f8e16a458984c48ee715143b9854c8f8f10bc026856908b5132603987131b5205ac2018481046e11a2262c4c9199e131461f44c98986132462047199b46120235fc6bf07420e7426f858b14191afe35f85ed0c1e167438e871b0dfa33642d48c5f0986151429485948d7f137c2c689248d5b2a34455868b96a615cc55482038a5e2de20c7cd3f1b51043e18780790d1610cc03f850d012702c40d08d0280371a2c6bc88cf01261a2c08782030e32136c2d4801b031e27dc324866509ca28ea0c7c9c1052e1afc3e3401b99da179c15782e30bfe27dc3568a690036386c0c7420381261a2c08782030e33136c537420381261a2c08783df09b629b4101852f0b16284c2b4818f004e004c1b6866b83f215222b4c59d0ad119962f3859d1849043e1878a790b521d1c2ce866b021e183433282970e32270c33083191c491c662ce830f0c1a043c3328a7919da17fc00d8a730d5b14bc46a401b8bfe0abc2ce801b19da0c3c2f3807907be382438c8703062e1ab4180841d1c3608ac3f78cd28e8f299426f8a3c8cd719ac53b468b89321a2c4638d71061e1d1c27284db11da0fcc59c89b906f20db42f682ad15fd238e0778d36918f35c424c88c7061e179c326861f0b3a0fcc1bd8af28d17126434548c99396137c4dd468b9ae20c3c345874791c62942345cd71061e1a2c0f588e307e60dec1b685488d1735c4049868b118e232454789cb0bda1d1a464c49b08c6024c6b88ced07be137c47683f107e62ce44dd80b3004a17b4156811f1192124c3038a5491db0c3c47148e983ba07e2464ce090a5a28dc37f84c10ddd1ac63588730918f36a446483f1118e0fca471cb790bba0f9a464c3a10b3a36a420180b516d91a2e6b8830f0d16259446484df12b123262f3859d1192187a46ac4f30ace10d46a1468b9ae20c3c24c868a8d1b16a42ca85c50c4d1a2e2f383df0c9a187c2ce8b3907e20fcc52889fd0bda02d4051843500260de41b685a9052e025c15284810d162ef407782410d19232624c864c916b0abc1958302915b)) (q (ReplayFast.packedGroup 6 0x2562358c9c314a20ab4358845c8ee728f44dd892510e60ab422e81ed01ea37f4398468d8b6a1a342748a73138617cc2968a29146e0ab439883df0cce117c26b468d92b229544dd892514520ab40f686b08b8b043c34685c50e6f29e42748a5a8b8b1a3400d830f151a01bc08785b51af213bc39b84e912b227cc14b8e270b8a26ea39bc4ef061e043c2da8a8d12be27e414b8e270b8a270a385ca8d11e625fa384c89b14e91a36037801b021e1a3438487a309de0c940edc59d061e1dcc1cc83a513fa076a384c4dd10322c0c40b81da8d1b0c3c2ce801b021e202c406895f13f229e414b868d0f4613bc2c882af1c4e270a346cb0303b517162358ac2803701bc087814f003610f632483758cca16d200dc14f021e16d400d84dd00ea053c581881706ea16742a28399143a163c49b401b861e053c087895f14ea27e453c801b052e16a421e870919b2198456082af0d1a171221ec10f0b3a10f22e2c70b0e121bf466c86250c5617146da468d855e043c53a830f0b3a29e42d4814f14ca130c346843d8b8610f42098399142a163c495468d8e161c2437e8cd90b3236cc346406f8e6e043c037833509c620024c2c30f012605e470680730142028c6818d5704e61ba2400c4e513091cde087806f066a26442748986866b01bc08783350c63280c4ec445d8b5217d431243358c621cdc6bc84ef00de0cd4187814f07ce1c4c08784e309ca290c52389b708ba1ccc38f8cd687cf0c8c1f3433593c618c40a787370e2601bc18784e914ae20044dd83350be235e452d899789de265a4f1c631029e1cdc389806f021e0c3c546880d14ea270c19a82ad1af229e427785a918be1cc468782bb057203bc0f5858b0e1a15241cf83968e6f1cdc4f1806f021e280e2718a0294570cc46814a1988d6178a501c4e51489278e39b806f021e276653b84e914b1271621983ee8e6f18c40a781af0c6201bc0878d7909de1cdc27184e51486291c2f689978b52060a39bc30f029e27142748a5712b2296c4f985a9052e317c7138737132e26ea4e2c10f061e29e44af8a7513f216a414b8c5f1c4e1cdc4e189978d920abc6c2833692ff365c6c584d691e716443b982b5056e381219ac33511e524d60ec827c923f14bc2a4476783560cea3a3c6030cfd1d0e4cb89908e1b05dc0bd80cd012d0b7608d82dc8d1736a404c831d0e85197e0088027075518c6037810f0b6b247c3a384e509b628ea2c8ca8d19e2151a201c5e70ecd0e5e50484e514290dd629985310d1101be201806f03bb14146bc406f8b3a07741cc8665080601bc58185b700e60dd42a2830f0bbe14cc18086890c661cfa0eec40303ba06bc581830f151a16742da41db861e2a342ce85450a8e0e4c0ed868883bb167420189fd0cca053c581870d07260774301830f0bba177c299852f0d1625fc319830083bb0c3c20186650c8a16744fe814f16061c341c989c503ba0e5c540440f924207b44aa4397829e0c3c20186650c8a16744fe8b030e1a0e4c4e281dd0c06151c0fc8aaf03ae18c42b1865e83bb2c0c33284030c8a180c187859d021e179c2a381eb03f22abc0eb81dd062e18c422f8563072e280c4ca4397926a21c44ec82b90d5e19441cb852d143216444974397872e103a4ecc2ad1581271646489e302360bca49ac5f10bde2712386c14f1606167436fc5450a9a14cc0fc4403861e100c546859d0dbe0e642a58d25011a010c0bd46df9552100c396830f151a1674332810f0dbe11ac70c84d708b60fac1e28d25149a152c1a48d9902f10f162ce808d07891b7e2ce830f08062a3458185b59a4a151a201c59d029e2c0c4ec85450732043c2018a811266163c50d44038b3a2aa40a78b0313b201d42a283930b6a36a42a3830f155e1c3418f83bd062e0e64201865f89c616342b9893c8807053c0878403077b181c2b38563077a16ea201c403145624d432f86de926b24d42bd8a848dbf369436f4b038b3a004c04683a50b6d28ce5408a32959f0a541224aaf9a7a07e415a830080ff17d46d2401b80fe006a4ecc14b028e053c03a85330a6233944ec8688932f13744cb4aa98c9a1992546c5df0a662a42540c4e309ba2a3a528c92b03da257a526c30f06060c144f882b512fd189e08588fc8b8f171c3134a33931629da515ca730af22852501c9c913f624cc14989628e230ce43608d0f0e4e274426d89d68d17052c03a868b04d61c443444093814a024a3d1c59d0f4609ea4fec07300f2026c0548dea8ea700243a949e3865618144f1821893e301d400a89c08b6b16d44bf49e380ae02644f0c4c5060107a600c81e9046e02da4c5c4db14d925fe4bf8688918f01d400f8a908cd7036468944038bda17c42f789e086eb100c05682370d1101be01380130a6201ba087c49906ea043c2328d71029e135c21988c686eb0c3c1ba84651ae2053c2408103090e1a2c54885df0cd5198e272898a86eb1264087c10f092e198c1ba858b09b625f24ecc50d0e7d25fe056823892db0c3c548817702f600440de809691fb0c3c3568303032a05da438c58b0b1a23f21bac58b12fd043e4388375074e0e741ca810f061e126c23186030d1625b434480750f8e0c8c4e0496d8c0602bc33b832312da082a4e0c303060a01dc26249b980ea01dc182496d815a1a4c2dc487186660dd41d3839507420c3c087849b0f8e) (q (ReplayFast.packedGroup 6 0xaec00d81dd076110f655284e314f90aee2bf81dd057600cc5408a7687cf177c03642bb89c60aea171c6cb0cd10aee2bf81dd0066262a0f2c81f016d076e0a7846503ca135c34182f880670aec019801b087a076c15d80330036189a0edc03300360aec18781db05c6274c551814f07ce2a9c4cf85f50b520ab46bc84a709de21fc31280f50991189e26e8a8a83b700cc00d82bb03b62a2c26e843d893229c215dc0330576160c49f4219855e2c5c10c42bb80660aec24c843c891f259426e895e887b10f426e85810946285221ec5810946287221cc2ad0871102e48e8a78871b0c3c0118686857700cc2f2830f029e17f40ee8de91af211ac20d84ef0a06141c37482ab055e0adc19283df03b6192467384a7087a1cb420580b702f60c7c07783050456303c37f86fb1a021cd415d897708ba268a0edcd79061e1794235814f0bfa106c15b82af03ba141c6f48a2b0142129c24c810e826b053c18783eb01fe1312087c1cd021d00ce00d81db006612642718a7a8067076c00d803309320ec2019c01b0bca00cc32481db094e17f41718135061e053c6f48d7908d6106c67384ef0a06141c26b82ab056e0c941ef843d0e5a102c24c80b702f60c7c07783050456123c15d84e3071a1ad2247c48f1351076e31384990b02128c0ed462b855a193a313c033094e17f432485e5061e053c6f48d7908d6339c27785030a0e135c20d832507be0aac15b843d0e5a102c05b849902f60c7c07783050456189c15d86b509c61aac37d8c0f12c224c40f98ace8c4f138c2c189008b87117c56c459983e223da247c9a512f2166468d845c887b0fbc009849908790d862e28d1b0c5500ce019801b091e0d8424d83b086c300cc00d8135091e1e8c26d8a9912ce21ec54a85a9052e06ac19d86c50cb60ec42e18497088a287a019c4db091e00cc24c84e312b900ce25387090d8e123c2718033093229aa019c5a9093214ac14b898f03e6189c36086c50de61a9c37e865b1b9609242ca85810b8600cc1b04709891e136c24c84e313ed1b1e09a848f09b6138c24c8a6e8a7b0dfc29e45c789c6233a1a5c34b1a121c9a058c30f02ee1ab405881951a0512ce25985c58a56165a259c6ff0df6340439a85c70575123e2f2830f029e123c2fe8d7908d6140c26b841b07de0adc009870d09321c22247c14f026a179418785fd1bd235e4235850709de135c19283eb08360abc262808d145603fc6e081788837377c54842f987d6131207fc0ff011a05ea09ac01b061e04d41f3814f0946126417c83b189c6136c53342f98b02076e27184db142506de3418391098904d600d81db09460be409a81b709c6136c2598a66836f138c26d85810966284a09ac6410bca30942fc830f029e17140f285e1026a135c6b7830500f2102c277850b065a05e419281b7016d0be625181db0bca123c00d82f90ece1c2c1d88d05052e136c50f887b088a06ac19d86c50d8e196c37685c30e76144a1d8c4db09c60ec424c88ce87630a5c2c08869076206ac20d470b8c82179461285f9061e053c0f285e1055604d426b830508160c5c0bc817b034603bc38583388ecf128c00d81dd0ece1e8e26d89fe8ecf136c2c089e685f3128c00d81dd1332136c2c0897c826b0ad417c81348d771aec385cdab05750a1e271899284df190417b843b04dd07962e2830f118e2a44183830300220064011828703ca0cbc05b84650ca5171628483e909a9113618785c51521111e223844c876326bc39c8950851b03d40f983b083b71794320801b061e168c30f413585ee0a2411c410f82ee05e401e810a80df0a34003401b83b604d40a7801b021e1ef403741db826a053c00d84e30f8201be0ed810f1af201bc187814f151a179c2fe84a708d6140c2f184d7056e1c2a39dc5a509de1cea3a1c58d12111c5e14b829512210fc621983f0866b11b42f141358036043c3a184e309b6263a00dc10f061e0cd400d86490cca04d40a78d790e2e2a443d1896d0022008c5964717829e0c3c2f085db056e135c6ff843305ce1c2e1f78013087b042c3864135866a006c087843c8037006c0ee81348d1b13bc192462790ee1d9c14b895c8b2312ec17443bd8e1a0dd6020817a826b006c037810f0c820dd200dc06f021e0c3c00d814f1af22a342778093064a076c09a86b10bc2176c15b84d700f210cc38583ef0c2e2614009836d0c2604f4346870c826b053c187806f021e35e4277832503b62a3415785ff15862a442c884730022185c4c286270e1a04d4309401b821e006c1de87170b69006e087801b0b691e8e5468a9119e2004401383ab0a911b7e702854480372c0c2ce801b0f460e6436f47a389b6043c2718a130aea29a238bc06f0bf61a4c297830f0b3a1994581856903b6151c2a289fd028e0e4c3448aaf03ae1c5c2b143bd80de17ec1de84a30a5e2b0c15785fb021e0c3c6c586170c26120c2b3877381320b2c18043bd861e0abc46386930a5e167458185470a8a0e4c3448aaf03ae0c9c1de4709894e042a358c3071b3e0c0a2e2c0110046189a1cfc39f0a91006e00d85c500dd1a366e185488b8b190408785c4891f190418782af0656232445686d305ee33f424786848b8b19940ee85b4803701bc08785c50c92199439b810f00de006c2e286490cca1c2417185b51af213bc34685fb0c260b9c35884e90ee6) (ReplayFast.packedGroup 6 0x6c18788c709b603fc2f4843708c6292c4ff8a9910361a0c2f685110c1e273438e871b0dfa336438c84b3152503fe01d801b09920ec204cc06d0076006c15d81dd013103761c88afe8133136c24b858b143d01b600d803b0066269c03680dd0bc20aac1578b2f0076006c0198ab701320c3c0a78d6f01fe135c281873115fa086206ec0dd007600cc00d827b165d037601d8033003603740588b2e81bb00ec019801b013210dc597406d803600ec01980990bd220f441f830f00da191430f84630936037409585a3036e1202036c01b007600cc597801b007600cc04c85e9107a20fc21b85db03b6139452e403b8afe00cc01d847903d100ee0e7806d00760abc1438293056a136c4e7875f12d10ad615782ab0bc20c3c0a78d6f09ae10cc10c80ef1a6e0774338429380da00cc4ea806d0066212442581cf00760adc15a85e1061e053c6b784d70a060864081802909ca0fac530428780da0a1c01d806d0f961f340e782b7056a1784187814f1ade135c2818219020600a41f58662850f136c4cd41cf80760abc04c806d057619c40e784e3138e1d5c4b041cf80da0a1a095c2af0911043e1f8867280db15fc03640b18162043a036c06d013200cc26d829280db04ac04c803b055e0adc15a85df05561784019830f1ae2053c26b81dd09de141c28182190206073c3ad806d0f6e00a41f584e512b501b61ef84ef0eb614ac0f98ad90dfe165427285a5092e121433e806d00520fac5318a3714bd073e295897b135a073c272898c8257026401d82ab0bc200cc058831b025607cc26d896a8257126c15c86b50dee372c1bf848101de136c500887d035604aa18dc03b013202c4019851681630c3c24d87c7055e0adc15a85e11ae2053c26b81dd0a0e02c45158103015a028401481cd07d6025c0bc4219890205ec204831a807700cc00d803b04322bec55642198076102c10c85870b0a125c48d4219807600cc4b7840b0ca609ec2f48599061e118c06e8ab10872275c2fa82188873118c4b781f31b5208ac4a0845f0d522b3a10cc1f3151e14ac15684390432130422e44398a5610e2329c653081600ec32e86530b32161c205843700761d7c2b785850cb624dc26f892508c617a418788c7092e1a0c35084b3144919762c2849712a5196e24b89b08a6b181c2f180c78a6a031a329c03b0066102c23cc4970b02289a21bcd710a0a10da205c03b081602642c3893e8817194c04c85990076102c2f685871256137423c440b8ca60aec01d840a8ca709ec01d859901320aec329865b081511e6532896503e611e232dc5ed0b0e23e423c892a8ca70aec26444378bd20c3c232814f0836182c21b4625829e0c0a264c4c9086d16662bf85988b870e442404599807600cc4d0453d89c624a2264c38d061e053c2358d7906062a4426b85070a060c9c0088019004e0fbc3298dc8896736dc29b8688886f0c3c0a784371af111de36e8dca807715fc26d803a88bf1b6468082bf057203bc2e5853d090100ee04c8033007609ec149c49703cf160451040dd8646180c35f820a807702642f48033071a0c3c463803b03ce118c305841b029e26744b58a9d1046280447681f3035604ac077848106fe372c3788cd90dd61c6459c8a9b0d060372095cae5057e1adc32e849702560f4c51042198e621ccc2e1866683cf00ec31080990066079c0a7899d12d628044768b3503e606ac38841e78132118c24d86210bd200cc1878303060e1ac447e841b062e08ac04980ef0c0e35c454d899d153a16b4259403b83ce0264019803b09360bcc10c403b803607ec04c803305d6126c23188fd0902125c0a7803b144224e443e829300ba2d0a0f3c0990066040417981e7043302642f48033061e118c305841b0432053c1958a9e83cf0264019830f03ce0a4c6b8814f0a0a10de28386b0852716644ce41e78066026408082f3003607ec2f4830f086e0c0c5488307062e079c231868512ea281c4f289ad0526252221bc167029e310c50081ab10f90d862c1893884f70c3c46384c883d315fc04cc0330036026421e40ff93b62ad46b784ef08b9026601982bb01fe196c5588aad12de268404c81f3055e11dc4eb4099813200cc32d80ff150200cc4198624813300cc07f8a810cb600cc50282bb071a2ab429589a112de20cc55880ff061e053c22f8303060e33c454889d7062e0ca411580990022079c2748a590ca607a41f484d704f613bc21b843b06c22c04372465b89c603fa327c2ad0bea1bba312c30f0993053c1838cf115220264187814f060e079c0138303064235e4235850309ae07a439683ee839f1f3c3e8830f0e5a02dc18f89bf039d11362d48596821f053c15d830f0bc20abc15b8d6f09ae37a42818507145602b4050810f026a0fbc009870d012e04dc0bc40ff80660aec53b80ff089a2724389814f131511365438a89131614ac187814f089a0c0c18285e1045635bc27781ce889b053c408881306420c7c2728a450e5a386405b41cf8b52117468d859681ff00cc53b898b00660aec5448a77132a27ec543852b1022258c409830f029e1394522845f13920abc1c6844d06060c1c54880ff062e0ca4115809903ce194c69083e909ae09ec2ec84ef039e10dc1b0856b0b5a2a0a22fc1f30e720ab42fa834b0d5e1944277845f1add0aee15d801b099229c40ee86268993))))) (q (q (q (ReplayFast.packedGroup 6 0x182c0e38557001217ac24b87d3055a15bc47181128adf002424b86e90ade13943f4456f80120e842b787f08aaf125c1d944f589ce1dda243c4e31021071e30186070c1617f424384f510861f3c3ed86e9109a2044055809d00b2015c02a8017001619f42528765021603d426e88231af21dfc0e38d07034e1abc5e58bef17ca33642ab82c31bad13d627a86e909c61ef227ac6e90c161d3c2f5860709ea183c38e8d0f0012203c3fa84a50c561d8a27ac5eb0dd2183c38d8cd90e3a343c24386030dee0d9440a84a509ea13c44048d790e96341a37bc4e30dd11bce301805900aa11ac28284928de3015c02a85df0bae0b6a374c6e90f391bbe30085ba8dd31ba42c688308dd31ba402c8057064a17ec277873f0acd0f8e297805900ae0f8a0b8c59f02e2152a374c57710551a8632286a08dcb02446b1422d8c9608b236ec8db11990f262d083c88cb3167c32c412f825e066214ec29d053602da353c6430d4d1b6667984288d9701141d546c784660c1235fc0f11a6d1ade1ad828385063742353c4fb0a4d1a8618589ca880f0214203468980e601e420b468780ea01e426b446f886e11ba339c30f00ea01dc05280a71aae27c2338c531072a1512091c12902462c42333c5df0bae0b62331c313038205f232ec4d109ae359c0ce80b6872f0e5c27184e91419196e30485668263131423481310051196629981f50a8d194e074817a880b0284202462382fa05e40728dc28bdb00a40a589c0866b182c19a4195832a1ac22e7c4f71aed17363b08b3310062bda2ccc4e911fd10fe303843e8b2b01d403b830680bb1d243c1805d0f61088e1118736898f01e4263459189ca27ba2c2c09b014e0a7a16ec2d705ba0bca18dc14d063515e623585cc8a2f1ba426a4511808e1512264c71305dd06660cc80eb023d06260118188898f0db401444498cb20ae208dc11b08923634261c28b04211226239814d091212ce4e284d68913134426983ef029a33920a4c14909a504c607e830f029603b40bb813111f911e600482170f2111de30484370bc5085e10b8b430f1231a222ec45d197911be305843e886f0ac4237404180821ca210bc217086d11be159802888bf00243c841838bda060a22eccbf0c4632b2111c4e309ca291a10bc223042e2d32227c60b08de0acc2f144498c16345221cc091082910de640878916c510a6022810a8817039c07485e287e3164430940a3814602cc0e643e38bf6159a17cc2f9190208845b1413782f204dc0bd438d88da0df21c5c20519e90dfe14c8e26869702140bc431b88e6134a17cc21f04522d32095c49502550aee18a8085053a099215ac47107dd09ee2f08683029e09ea149c0090f5d0a360a784d680db01b4144c49500350a1e43e84df10e909ee2f0875b05f2135a131c58113050866295859483b70a0419841b7865604b2036c57f00d90376304856281630e2c06e406d80da02c42ea830f036e168c30f812b0036192c32182af0bc20c3c0a78d6f09ae13f427c851d00f20fbc0bc8a2b0026028404b41b7855e006c0f381b703d2086400d81e709ba076a10cca87132a27245368a890a5617d42d48219098e130470742198b52193c37f87330b2a130c22e41b78036079c15781b704f6086426e8a0112d6274459a842884330abc15b85db0bc20c3c27f8715025a0cb419782fb19fe128410c811f093a124c33e826284f713744ce41b792c62a1c4ca89c913f629b40f9852b052e06dc3eb8df315110866006810b175d073e27d8d6e80db006c03681cf03ce04aa0f4c3230259079e27b8d78839f006c18785a30c8d01b6058806d039e006c13d84a1093a13744b5899d10fa0a3451041cf839e006a0edc49d03cd073e24e8581143501b603681cf09ba13242c08a21093a006a0e7c583126506de0f985f50e720d2c15686b90982173a058c49f003501b618788c70036190c27f81dd01fe180c058849d093e01b40db84dd153906de00d830f118e13fc07f86030c8602c424e86d3093e01b40ee84dd12d626744e88a2103e60ab41c4847680db2044019806d01f1024e1878147012504ae09584dd026b137c522412b94da13a452740ff861e0cbc0a3830281bb0e2450840b1865a0c04144863c813312e4174406d8c8618dc29385b11ae500ee1968835060100ce2278449016d006e01d801b00da209c4148033154a0c3c06e80990bc20aac157899f13a617c469b80ef090203fc52984df1516053c058817702f606f46f040ff8bc206da04cc0dd0bd200ec00d806d00662a944138829071a026454584df14a6118c24b8683144615e429a8aa081bb00ec00d806d104e20a40198aa5057629c455384e909ba17b45298a8b029e03742f082ab09ae267c09a8df510fd037601d806d003629c426e8a8b057609ec264406d8076006c03684db09c62a5453d801b006600ec0368ab5134a0ad404cc27b086d01b627284db01320abc15585e100da00ec00d80ff0256292c4cc8b05103a206c34185f101b904ae15782ab0bc20c3c0a78d790eb6077426b8503043203bc081812b0bda34dc3e182f9131104ae4d483e313b903fe271806d0076006c15d83b114fe35e42f6899681bb03742624099807600cc00d8099092e045a04cc0990076006c13d83b0813301b401d801b013203fc15780b109b62c144ff8511153103fe04c806d0076) (ReplayFast.packedGroup 6 0x21140888dff06861e946f2821f0efa2b8c592815916610a9608f80bd014e007c10780a7014a01dc03a869104021804060423d80e601dc15282f715ba08f457142f7847e09045a0411f823e01dc03a8309060a178418786870f01047e05e83e5017e02a4053811f084e1f9421285b905ed109e053801f0a5e17ec517411f817a029c00f84270bf2047c2978a2e823f047c17b4427817a0f9421384cb084b029c05485bf003e085421287568997029c05485bf108e1f6442085a906322df2213c0a9014e16ec27944258aaa044220fc7690efa15f43ba43e5859a02fc3f387ab0bce0ccc00a80a50152026c05385eb00ee01d418480c905d617842ed86690d390ed604d8015014a02a405385eb0a5e1594377856686ab0c3413242018bb60802169c07300ee2e645ca823d173502f605e83e5059b026c0068065097601820e9c82d09b620820d8c07700ea0cac55f40bd836202f40e980a7001a01dc00f8075055e33ac0ff82cd0aaa0b4c3d987c504222cf2169c1d30aaa003400f81ff017a15c4053801f04221e1c3c181f316790b36006801f00ee01d41578ceb03fe36a4053809b10761f243da81f304221e9414f82779c3e2cf20d8c0bd03a609dc0d88111814e02a42de80a7003e085403c8b5100ee04445ab8551108109de053801f042a01e403b8621023e06c45a48b5102222d5c21083690aa209dc2d7883b0e0a1b442c080508363155441d884509461fdc2c487a4823f029c05485b882232d242c98b56817b029c052807700ea02f421281110bb618240604111859a06c408f811105a6107c2b042d3817a1612166c0bd00f201d426b85d90bba16142b0411f823e37a40d8c0bd03a602a40528021001a143434c8495093a14541d783550ff5047e21280bd00f201dc03a811f16462d7c5878b6109960b4a08fc427017a109416980a500f200740d88b8f059a047c253884f09e2128441942cd80f20b345b741b1817a10940e981b105a7029c0528079003a01dc03a82d30182047c25385e109b22092169c0a9014e182416986cc83630da4210854f014e029403b801f00ea181c1da86d50caa06c406085df145d06c616082d303622c842658b54884f153c0e9807900ea2c1c58e8b190996109c1b486cf163a01e458c8075160e132c0398ad707f62c6c3a48dfb10491d2603c8b1900e62b5c054809b004200341fb83fd162a0eb425a8458884b02f421283e48d3302a4052849f0a19109610485fb0152029c6fc86cc841301dc03a8abe817f01dc03a80c2817b02f405f83e4819301dc03a830d0609030e1858304817f0bdc30080be8003056400040bf80ee01d455f809b014e02a4052801500ea17ac1048566817b02f45f8884b00f201dc5ad8b6f017e164c5ba40bf817a01e45b78075164e2fc431a8dfb084a209205ec1d307ca0c8c34c40bb814a01cc05d8ae3018603246998ae8817702f405f80bb16ce34cc59846998c82180434c85650ace18d42ef86d30152026c010800d0b2a187417483f1097227f41d6845b06aa1fcc2c187928d33029c00f8d2287cb30c441f42a595c22cfc1218b5883a71d2c0e98ac5014e026c1f286990e9218bc31a89b90c3a339c6ba87e7054a1ee414b8b648d331a64425474980ee2d7403c8b851716164c425469980ee2d7403c8b850b262e2c2c2c0a9014e16ea0e9c073014e026c0068077003e074c5a381fd168a30bc0398ae700ee2d7412085850f0608945b241d38a9e029c00f820f169e00343a4807716ba086c0e986991701074e03b8b5d00e6074c573474b8e9615b42bb87a087cb01d4594807909aa0f9441247579716154c5a7474b8f4a029c006801f04222d3c10d874983fa2d1239fc07716ba01e45c28b8b0b26212c27988408e7716743f041df8a5e077a044c089061a16841338269046a036c58680288e7327e427388b08e6f235c27188e48e6b139c27188d083cb0c540f243e987d213e4268429d829e1c4a0f2c29d03c91ade46b80f5114909be191826f0d020bdc18586450d6e1a82396c5e919b9077e0ef856a8e530f841f98cc88e3308d467547118b3e33ea386c59f0a8d11be2378028850710ec1414003992632546418003177118463088d508e17009c00f801900220c3c4f047098bd2187a267c4cf060d1a6e21d869a8dc3039407484d28db732ac2aa8c868d5b01342dc843b0c751a7634e82250436320234ecc73043e31a233dc67b1922154464b467b8aaa154c665417f8d5a2e7a062c69d172d013e5cd8b9717222e4c5cf8ba1009e1b6c0bf80c50842195433d46ad97de05645f0469d97b205645f2462b8d3a18ac4a2856d128d1a8e4a2890703e623ea0f7c1ed03de269a34ec58d0afe15cc4a14669807223a2315c5830aee2aca2f5cdf7016d15be1898178884b132c5b943e59712132c5c2407d80fa2182091c56f02462bd2142c03903fa07e42cf854483bf077c142820e843b087401c80a100c1064e356819302ed0f1e01b810a84e30f1c14c8e2484630db44e2422f89f6134a041c5dd09a6135c1bd89c480b714146b2400580b60be2001c59304e210941fd8083047e001400183e5045e1a8c370408387f608fc2c982710192020c334869d046115be0948127179d12be00b800b095e2cb22abc14f038f0c3c1814113838e044c2fe84970cf9044e0e386070012044c24b87f48227)) (q (ReplayFast.packedGroup 6 0x308c0938b74859710bc22d42c98a0e0522163c0d703990b0623f8428827b0b6416d828b02790936191824d0cfd0a0e272895684ef143c2e342758c6a1a6a135c6010a0216c431b424d8c8a0d741ad82830c71090e022866d075d08fe121823f18e109063258ce6847b16a42e242398c0218ea0c5c4231b8900f60bc803d02ed054e021803f02f50336072819102a50256066803d012903860c580e0845313f40a440678072019a075c7131b520c740758de305bd089e297839e844b13ac45e4221804a004c082421f80f210cc6e74125984230040928b7084370c2c1ae42158c960c4c6c3420f8b42115a104c0db19c5080615686be83c3167c2a541cb81f6369a0d8c73709d6139c53b4187805211a42e141858b42006a0bfc5a1087105d61478dd481f30c4c1af40e181f203820aec0cf049a37320adc4091bc1056625182f282af115c228845a827b07841084139897e0fd208fc3bf047104463908dba820f0c54042817c818b122c24185e28183129417940bb983e2daa04cc0990c2501a60348ae3043e2b7a034c22104522eda032cc471945017627184e7111d01462868003016d00be017815704ed00be112822704362d2a00fc94f09d6226200ec4630d2900561eb854480030054000857f0b1a162c3d087930b3a0c2200acde9000200542c6879a802b000426f858d0f290006000802e800702a4052807900ea145a000c00300420074006801f0002128c135400180a2026c000800d014a005425381cd00e601d40ba801d0932042a000c4a70932003400e8107002a029404d8051039603042fd80a700e601dc00f874d0222000430986170c320a9c08f805c8003005404d80a7054e00541748051001a0074083874d0222030404d8063014a072c001807900e6007c03a805d03fa1af42468483090a100c16382c9018a061c0328aed15de2bd405d8af900022b52032c22104522fda02ec00d0136018c039807704be019402e806905a50446052809b039601dc3df8be70e821dc40d5877a80cb01dc039825f00ea2bb4577823d0ed62b5200ac021000603040538015013601e400e800d003e01d45a384a71c020c2c032820f1382120c242849906860d0426c810b1bca04443a681f9018a055c578822515e903163cc84dd0f3503061dc800280d3090411f8bf480a3127c017404f86161652025c5a119b900be701800307721fec2c787aa800b0f3401740038006029c04d8005018204e402582a71751012e02780c50182026c053829f044e08a4025807900e601a40068077003e01d40fc81b118e631e461b8c77176a31bc10882cf059610841b483cd0172153c60b8c7500a2061413a86568273013c06285ff01821864309815b00ee01d40d882cb157d013e06282c10182029c052809b00f201cc00e800d00ea1e3c09c813d05ca0b2c16387870e8a1654187815b0ed204140e2829f034a03c43df804f02ba2f5a09ec5ff0c26186415241398412031606080a7014a0564062878f0f1608043b482e9027204f419887ad0632085209ec0c102b2031409c82e904021da403980750bf219041f8813d0f260f340bf421580e601d409e8b9c8403080409cc13905d1080603980751b8e05d2062c2150c8217e41108159002a0294054809b014e17ac060807300ee01d417483f1027204f40ba81b119d60804062841e8363029c04d800d003e06c210ac015014a02a404d80a70bd60304006801f066203240d8c29f03f2055a0acc0a5014e03045f8833116f60054010800d00ea18644e040c1802a0294054809b014e2d1c2f58073003a003403b801f00ea02fc191830b0182176c1008dff05ce0d041a185bf1bca041408881f902ae1e9c3d687a50f0e1d143b485ad01e21b8a0abc2210452089c633411180e6003403b801f04be0bdc0fe400580061eac11382290442029c04d800d00ee007c03a8111000a2afc0ad829f03f2319c1658c72800b000c3d58221044e044405480a7014a005404d85eb05d60a9c00241118fa201d438980bf06461f7418b884f055a17d438740bd8bce167c2e4400382b2007c05382110362044405e80a900e6007400680750b72380c1668215097212d4255810b076a000c290817502ae107a1dac7a50b1e1fda10ac2cd168e02a405385b9042a0d562ce8354842b007c05382110152026c22c80030f4a1f9441688050532110c5b34003800608545ab435593fa0c261cc8688854b0abc2ca400380ee0a9403c867b00e6154c2a88002854b0a942a9855118f90a9664f855518fd08562aa8b8a836305640d8811082b701dc03a82af19d5055e039807515b61d440bf40c5974a03140ab815b175906c6053809b054e2d1c7014159822202f40b680a9014e06c42dd411f84ca07e2088c0bd076a04445ef8111023e01dc03a815901920c8c6758341084a176c6ff884482b330cc088411f8136003403280610976380a088c0bd023e0a940ac811082ff2eac0bf415985ee029c00f821501360034032806103f2056425d87ab05d61a720acc01f001a07e4053821501520c8c25d8d270fba212c3e887b9109e21143d581ed0b5a2312088c0bd023e0a9417b81110646056217bc07300ee167c1aa4159801a007c0fc823d0f721ed43c186410bf20fc42be87b082230a9408f80bd0152029c052807300ee01d419880c11a4e109418585db0e7e) (q (ReplayFast.packedGroup 6 0x13ac46141138522381a06ec587123502c626e8918815f137411240ad942e286c2c38916815716840488266813b15fc4f640998bc20a32032c30f029e0c1202cca1b016228b202bc30f1b25015644f81f31181014e27d8db8809319fc2ec81d109a100be11a8091005e0dbc1bc8d62805f0024187840300520bf4329401981ae0e0200bc20d01b9002600b849f0011005e00484990131002600b8009092e0f9c3cb40178012117a005c64b06260d8a004c0190cfa014c3748049003200241b2802f0242019400b800b05de042c275824d03820dda029c04900320024090872a8013002400c802f0fa6335c38e8d0f00a60a4c41783b280a701240048019005e1f4c24a86e90be202bc04e805308b613943f483a1189a0ddc10083b280a700640048204805f182c017404980321d4c250804900321ba427183648093006424d8752805f019402b8055055e0c7416f4019892e006424e86e909c613d200cc49d0dd20064024802f18c21d3a017c0650dd202bc055802f0a1a053c389874e805f1ba4017874e8093012424e86e909c611bc40a4049893a1ba4243849d0032335c38d872319b21bb402485f50c4201940dc81a30dd202bc055805700aa13bc28684e30c52144c0c1814f09ca0c5c26487ff0b82071c0c28ca10baa0d3a024c49d0dd2136c6bc84e3101100be032805900ae0154198860b1b1e0d0c0244019802e002c00c84a502160bbc3f1875909ba2fac3ae4019894a0194189800b002e042c0be849d0226006401782511b5100be032831302fa00bc029831d01f1014e032805700aa096c30f85d51a76048a017c06500ae01540178353068e0b52017c06500ae015410b83451891006600580ad013a015c0298019054600ba091c05700aa17542e882da818312dc17740998012016402a8325022613bc251849306ca11ac26e87ec80cb00640058065058a015c029809d015a0a7c017c1f9005d019602b8053058a02b404e82a702b2026409380c100aa0a641c582f3038a019417c8122838b0264055809d039a0d2c0e2438b858a015c02980ad013a0a9c337802e82b3049c04c81590ea50cee1878cc685cb167c39642c580121e4416284a30f510b16093860d05e60266252812701320b9433e80090f220b142bd87f4858b00243048693040b161c3f840998012129419d87f9015a027402b80530f220264153802e813300243e983b3055a1e44060800b003207ac0fe872707c61abc3fa86b30bee08141c582c50ffa0c5c2fc86410d0202643464449862a02442d0826886970c542cf864686771224093c34b0892049c19d8758824f1294093446f8de61f52224c12707cf127437b43758a322faa1a5c121024e005c005833b021612745ea433b892e049a198c05900ae01540ea8d8e824f0cec12680170016049c1b2834b0215049e06083b3024e19f40048495093632141ba83310fa50cee093867d0182068c004837506761f4a1bac05700aa0b5437883170012016402b83390d861c7c32d860f0bde1fd219dc3b30663335c39286c90d3e0cec0f5829106610d2e25086f6849b015402981410b9a1d4a093c4a3024e129c3a9412780120d2c3dd80c1049a17fc02a805705b60aac004834b0f220b5418b80ad013a014c1538331053207ac5b18c1d024e11221a5c4af096a2f52198c05700a611e217cc4990f3d093625180ad01562fc419880c1001209345f8805900ae1f4c3fe87f106320f8c36d87f4849b2fc412680090ada1fd2126c0af015a016402b85fb0d99030606080ad013a015c029878d054e0be210bc05700a6085a060c6770946030210ec1bd06950116022837483af0c2c19189b9049901be2ef85db0bc2159c03783e6822f14cc0eb8546822b12ac08a81170b062482103c4e9142104fe186830080c30cd4237403987b6075c030813f043a075c01c8053040e084408c81fd014e35f4142413f80c2156c10381d709860f6c09f8667050915862f1855d88e611c4014455b87b6075c10ec03903fa14bc1424061807201840508ddd07b6075c10e855b050908762ae821d0072018405085611bb9157601c8061014237741ed81d70aba0a122b0c1d702da07f22a7c8fb052e244a136c07704d914de04f80b308b5148618583008a3713b427488ba8a2f1b9c27584e911950b4e26286b0859f0b4c16745158c8a0c8c07c4501812216842db44f38c0a13ec0d644cb912e13ac49944bb89d6214a25cc4dd11b912ae2bf8116821b0094009810c891b07ac716448b8cb21b7a244c60d05d503ce24486b701e603c44ca448990f2214c07b886288af252414c8a0688a3139444042638afe098a21cc4eb09c6228a213c8a109ce2642212c42511b2139c53c442589d6138c473442389d62252210c73909d6138c459441f912613ac496440991be13ac53842b39c2e1342075c2b301d500762f4801c880f0c4c40f43e5832e146a011c02307c909ae189840680db14ec036400d804200320b7c64304d502560b78094819b059c0664403861e17b21f8c46b0cb90f960078488801b003433943d78a621fba1e6c2b10a6d0ed60218d0c867f0cfc6ac41d58bb207521d7c78519690e7e025801a86d31aac124435d890a0d0629786911a8a1582184c5a10e590bde2f3861e85d316846ba42d9825a05d438a42d38b5216ac55c42cf9576169c55e42cd98b2) (ReplayFast.packedGroup 6 0x3a4174801700ce070c2978609002a179c030836f06da0dac33687210d220b4405885cd0a321342058c58b0162245a062c52f0c12179c06240618002011c14f82db03aa083403041d5849e0752074c4a10029005e0e18001123e005c113838f053e14bc30485e700020ee4030820d0d2101060748428802f0b2c306801705e6070c716859d123e182400a86d9064a14bc386891f0cc60704020833c802f070c48f8e2d0a5e179c00082b1044e0e3c14f801700c10cf6716861706ba149a158c2b103850c962c581bc85d3162c42a42cb894a0b2a105c20b124613b4447420b89d613a444640178c12083400b820b051e0b5a165c1c31c5a0ac62ce827f8b16245c274891484f715cc48241198b3e0c9200ac01500d6125c08c42098ae621720c4c025002633ec2cf836482bf084413f82608233005408bc58d0ae624f4271892e80d7162c0af401583860054035852f0c1200041dc8691041a00e410b8341083900e601c854880d701ac0e181170bce14bc38681f70002167c338846305b5045e0e1852f00d61c3400081f70b3e151432c85e7089e00a41c9811680d7070c29786090bce000408c818919f601ac231816d008e0b6a0b6c5e700020822035c06b0c1a12f20a0c33d1a9d04660e1852f0002247c08c8395003a0ac406a4119838614bc08c854680d7126c03581c30233167408bc58b072d035629783a704f501ae0e18e2d0a5e151406a8cfb008e01aa06ac1c31c5a062400081c30bce14bc2a28e2d008e0e4c14f86090052031608b80c50d2100560e1852f0c1a0dd4165859f0a8a035408c8569002a11646b0816c823314bc38681f70b3e151432c83750bce0004229845b07420e4c06c8029097a182408c864d05d1046608c82e108160502165c1c306ea0b2c2b484591ac20ee40b64375885610bc0b642cb88a61674716852f16ee011c0fc80171ac20b2a1a9c3530ce2179c00085450bba175c10443658002085c16a854486c71bd4132435f853e0d421a9c0010a9a151c1a5c3a705a90d1e27184e514810cee2318492865313a453842c988d60b2217cc4e309d22492173c5e908ca178a13dc5e900aa0b6a01cc03907b909be1938329016d093e2ee84910cb508261988480838715fc1044175838605d2104c60d022a1274104421b863a086a116c4f909a20fa411683ed0dad0826127820884db0cac19d41e588760792131c3170675096e2d985b1016d095627184b11259093e2c6860d022a138c24b892c848713942718a3e841718242b1865b076e16ea104c58d127507a62c6892c838b11b417c41bd838a146c504419381160eb20c2c3751ae105a618a855e82b3230c083c4e7092a289a080c64b038203e206ec6ad0c7100c623182f8803f139c4614009803e126400480310202041c06e84e7144d037627380dc820f230c2c3888a820323042738a22810f021c27684e71419021e45f84e51171002600f8499010e007c2f48645001207a41cf4009810e0c4c00f85e90c8a187c2d180870626007c2f486450c3e041c00486a10a2a05f4127810102b100260438313064606f40dc81b30c061d1c10581d70012056645682ee820f0c8c12d82550a2a05a406140bf817e041c1fd83f9177d041e65883ff178102fe5e18cbb07fa32ca043c01f0932021a04ec0b7024e041a043c0870062006a043c087013a27aa043c185006202fc00f830f0bd20564025808704f635c43198624810f15fc043415983ba00c40c280bf0afe2ce205fc30f145a288c05f89b3055e0cac3128158817f0ab466b869f0be234dc39281eb01de1b2405f84e5141d0616131898082b3136c50f40bf9b4e1cf422440ab862a02aa056c1990325021e51084db144d00c624a801f803e285c2c18916803f09b40ac801f064602fc018826f05ce09b40438396806302b4136801f068e090c0ac8323061619141cf8185037200c42ea85d106be148407f867f0c7208240ae80091a26306c0be424384da12f2043c323061619141cf81850baa174429080ff0cfe18e400481bd080e036c0438d13048605f21a3c39704db07a400f404989f60122004c00904d90d160048560868700242ae41d78012075a030c00900c10cc600483b485a7002416943258012122a137c00904dd0b6600482d8843f002410f40c78012031a17cc0090a690446004811082eb00240ba41878012061a0f2c00903c90b6e004847685ab00246be405180120142044c00901110b160048454856b002420142a780120fc2098c00902610a8e00484c680670024019429f801210da13dc00904f50a4e004844684a30024262424d80122702112c0090e75085e0048e04840b0024708418380123482093c0091ae50486004842c816f002405b40af8012112a014c009005101560048468803f007c02a8a150306085c0564055893e02b400fc01f040a049a00fc22502b2089409086410bca071417484eb015e007c44f84fb00aa0a5c34086d3062e1f5c45342258242081410bc5e50c820e7c1cb4205893e04861028159040a048427588ae8243085c096832f065a0c5c27f82050242190c369857f0012190c3f989b300660f2c2934217838a08160ee84dd143e15fc510420189ba13a450541d189f608bc15a84d4838f10c426c41c589d613a445c418389ce22ea0acc4eb09c622fa093c4e313d1048e2d08ce88243)))) (q (q (ReplayFast.packedGroup 6 0xe3e2cf81f7074e15320c8c191058d0e2e2748a82840f081c50d43898bca0e220b8c3a102e10e26320804a86970d2c0fc438587260e9414f4383861a22d21c0c94109c624ca07bc96301ee22721aec35d09b614f2164c2c908a50df6110812886ef040c022848086eb2aac2728a5e80ef1a0c098407380ee01cc132436f846a1c2a0f2c091062a369c1b78178811b02341cd40ff82960c1a01dc64506260c8c07f803b0cfe079431c436f81ca10a21b4c66d085216da1adc0270819082e2f4846502da082a151c02105450ace2f282b2822f0fdc08b402f80ee00ba116c07b0cc508a63bc822d0451086e170821a81f30c4c07c8d6d06b50d9618788ac86c7047409e435f8c9a057c00d427d8c8618dc6b4852683f317740fc848084ab0e9c1ca825481db09f46d4405584a20154014847f01d90d7649584dd126d05c60f081f902e1037630180dc85070a0c27484e312b10d1e1b486b4868b125432642c58c0e0b12002c559000a0f740044325864a153a0f1c1e305aa029c108434185aa0d1219ec58310bd0cd643e83e110e90c9614c832485070a0c4af43299266160c53e4325852a253217cc03308290ba654384eb11e10b6e70d841685a323ac2738aa4855323bc2768a5e80b30aa402c41498a1605220d5c3710a7106960d282d103562392168c867034a22da166c85309ce2202165ca3514220f845104229845202da0d4c1a910a50b263478416856711b41c142a985520acc53e427784ee29b427088d685670e141c48a5c85530e1c1c48a44838f12140e341a788820aa20d2c1a7034a28120d4c8810352219a13fc58b04fd0a9e087837c85470b2415182a680df0eec037410f821e00941f941c5887e071401442b188263674002418183020b32154ca110886289a151c3ed016d09fe2c0888284f709ec2a98555197109ee64485511919092e125893484af095c1ea83cf16d5099e1d782671b222dc213bc4eb0971099e5e883c316d5095e5b883d31965095616a835e844f0cac27940df88ca037c1b684d6844b01dc0398dec843b01dc0398266841b083427184e913e508362c889f8808f011c1d88626823f028408f420b80d6178a104c4fb0c7d037e23284b301bd00662248019015507e608180fd05a907a662682a302fd05860b0805e83870c4410e418f81aa0892035c5db00d5010623e804082e703641f24023804a008a06ac53101a904a623385c28113026c0444117897e1ca2035c5e102e608ba023c3b114e100e60e0866301ca15ba005c5730b1a002c00a890f002a002c01c806b0b1a070c2548569121a13a448540398ae616340058015121e00540058277038601ac2b481b6801701ac24b800b0b1a15fc03581170072011a08bc06b096e011e005858d0afe18340f48903031e216a01cc2551275002e13b806b007215a42c6800b007f0be449584e5124500e6035800b0072045c1ce803e801701ac24b806b096e01ac02385690a5e082c2f8858d002a1834177800b0c1e1c9436481f903d6247c38682a10412240447a871710b209fc200812907b62d8a104c4e910ae063c47f41f98d3e16640fc40478b1a01ac1048497008d082601c818f096e082201fc4010d3e03bc0f584810bba1522005c56906260704005803f1c5a089c6d6817d0ade0394085403f8c4600fc12b82a88417082c10684a900d5082e105858d008e16342b98422841701ac13d8569041509fe47a805f122109ee2c6857f083d09de24b806a841b01ac24b806b041a1c02121c24309c613ac470424394e6139c469420b8b1a082a106c20d0ad2045a106c57f010d08160a5802880df175403741d584860ca452941b7836e26ec27489c2836f139427189b6828706dc4e184e71151021e39a840880bb075402e892a80d7021c03540ed862a052c15a817b19d605dc07680850a460d240a18204837b0d8c130416d8bae05b2043c0870b16183408a852f0e1a07ac1068870810f021c24a81bc810f006c0de8495010d075e17781d6810f162c0de860d022a080c043424f8b421c220b9c4fb05f606b2018c5e9006100160028172837b062429781bd10e2162c127870c837b06f42c5858d122d08062f3859d1a9906f643881890b1606f413b85f10d3e2c240f580ef123e38b430e859d077a053c10041bd802a06f4275889e837b13ac0de88a70b3a123434f4277802a1d0a127c1eb041b005434f874283f3240434f890c83ab13ac2718890836f13ac41c418f8be20ab46fa41898c1a04520b6c5dd09f60acc029415f862a37ba074c277091d03561c98b768087378c0af403f807e010c0be40c58872109a058c02905aa0cd201cc58d04f5005605884970162127408b80b1002a18140e185e7000214bc2b483b9093a113c348820d042e247c01c81890dae016c2da40b180d6005430281c30bce0004297844f0162118c1e680c5072a0352062c52f123e1514388816c8163162c2c689170162138c48d40b1836e0052030c64b19b5005e1a38a5509d229ca00ac015092a163400b40478ae624ba00bc01700d6127400a4017802a127400b81c3002a1834074806105e6011c30e859d064a07040c78622808f0054074860d00c20bcc3258017038614bc2a280470162197c6f881f88163005c0e1852f0a8a011c30485e700020e4c14f80b1018a0d12030c1c30a5e01845bb827e80c3) (ReplayFast.packedGroup 6 0x34400a4035806a0e8202bc30b04660c7c18240538bba15042404047864a07ec0f782a1022a31cc17984b7054207ec19281ef18e60bcc08a84b1000500fe093802f89f6014c14781ac805b04b40014023893a000a00cc49f00050056208820f1b35000e00a80030476006a00bc5f7063216ac46a4003807e000c5198017002a008c00c802d005e011a001c0230032168400b80150006048c5ed85d50ba200ea001c015029e000c00a80230032005c189855f038635dc02b829b0466381a02bc21f024205fa01fc023002e19242f2839f0029008e00b8283002a0c4c01186491bde03040ea4023801618c200bc01700460062017c58706b9008e00a800b0c6202c421e800b0b060e0200bc0170033006c00a401780ba179400a8315002e02c41c48003029e0d34011855f0bfe0abc00c830706b6084c0a9802f0661008e0588315029e157c00c819506b6054c1284017802a0c5401f80170c8237bc2c181d4802f00fc06081d50b3e008c7058577002d008e01181b70182075432c80150446000c01f8083010e085c02b83710565021e04380148107088c01181b7007e00540418087863613bc04340838182075432c80150006085c041805787561b2c0458056810717841b6828c804703040ea8015000617942ff8315029e0abc1838023010608d41a081f7008a0782060c583007d021e1bf820c80bb03a400a85b50162011c2c1835c802b030c00a87010b3a179c005847503610056210805d002a050c0628087084a0c64380859d053209c406a408780ba03042c180868183179c36e87010b3a033c30f800b036217e406040d583d638b412140cf8c82002c0d840c18c3214143f54015818200540d840c18182030e043858300b9030602e86dd0e020d540608577048503062ce85ff0bca382c2978385143102e637282ff1c3502c60588da7062a157c0728075031e02c46d383150abe039403a80d503e902c606a80b103760d54048831506c603ec0a5817a816302c42f383150a46352a058c02d01220c542f38355014602e40588d4b01aa0fd406083c50cb20d8c1a1814d063605240bd8633058e0734073811f1c0d0306016835502e60c6c06040b1805a179c058864d073d02c601680a30172035405840b982fe036405c40b186aa030c01680a301620fd2061c02d018307d400c40b1805a024418a85e7029a11cc18d817b02e6065c07385fd189a0b1c2f18541089100b606083150b3e196406a8363016200b400781710a9a0bdc15a834903c9030603c809b01521de405c402d81aa0c541b1802d1b4e03942af402d81aa07dc32c859f005902e60bf86e50732116a016c5e7005a0ad2058c1b90395027e11985b8810302c4040801b013e020455588450172030427184db15062a6c1848d7108ca0e441d18131029e19343168614818302041ba40b981020dd40408aab03563134048808115560c3c04f84db1536053c6b8855f026e05ca059c23500d902060f38080816323bc27381f11555027e04f82a9019e027c2d088ef062213ac54185e901e9027e08c80cf013e0a6c0808aab04660c440758304813f0464067831101ba0134058809f0166051c0d980b91556157c52f84590886030a058c119031602c40f680c1042902362d08293011a07a20c5c119019e28c40c580b3028e0efc05c85db155614dc22285b91ab6030e0678119028e030c0588cd501722aac1df85e113be2aec1678c9919860b0c616819f1ade33442788a9a8317062c0f6c119019e211455584db1536155c0a785e1038635bc28180b68317033c188864b1bde038206ec1190c8a037208cc0cf0162277c18b831f06420c8c55d85f503162acc2f3859f1572369439886fd03da23bc13c822b07a2113429481191462163c4a3411987be2ae4422821114be0f8454d8023023109e62f380cf0b3e01845558845057602dc13c829d0bc233ac075c14f01d509e621984db04f22a6a14ec28d01d50846149817e83db033c18880f481e30a5441781ed068d033e06788ef01e2033c47781f1892a13ac54140819536125404040cf83e2006c32580ce83e3297c144838a8357138c54140eb89b62a6a058c60b135636a41d3823504660abc18e80b104220b5a058c3a70616251c05881f11566179c2cf80eb11de03d61ec80f189ce2aaa075c3a70b3e179c14e80611536136c55540b1816203ac6d483a7046a0b8444280f1057d02c64a3831d1b520e9c11a80eb04562ae415788450d6a1bec2c183a5156614a42f380b10af20f2454d84df14bd03c642280ef01e203d44778a8308c62bcc240834b03550e9e55c8da904560c744b9894713560a540f682450d521a9468086eb1156172c1d2c44d0b2e2aec2d28d5a85c7192c332418b8b06251a0bbc53b0c55033e332806d156502e608089ab03820c4c0bb80ef02f2033c03d803d0522192c05c8973012e199455981f3068e0afa05cc64b02be18aa040c4dd150500ae01580b903160b8c04040f781ee252a0f7c6a3074a07bc595894a874b25140f7897080df008403781c48163179c05842ad855a0c6435d4299853229220fac1f703ea00a21d0c17d02f203941e3439d8c9636021cdc0b51a3d06460be819102f506560ca83be872f028c28f4393887619e21c6c46d071a124c219850c839703540e583638cb200a40fb818e853f182c14f83630051)) (q (ReplayFast.packedGroup 6 0x4e12781090122188a007c0010005001e27288748003118c0008481000e0c340bd809101be125424c800b1671000623f8495000e125c00085a102d219ac012400181fa118c186800706ee003c0008072801f126424b84950016114c23f830d0936001c2318377002603f4077800f0086007401080e10b3e0d4a010c0210c0e031c1dd82a6803b01bc01482f104ce0072014c1c300ae0a8a012c0910592313200ec06b13da28e451389b5055a260a009c13300c6032c0bc40078932004c03a8007020603f4063800f0086007403a810301fa031c303849b0332053c0a382510776125423f838c8027001c24d849708f600940148013000e059c24d80430332003c24b8031005500a624a8013000e059c0b5800f092e0c3422980291c0e093c17e80f6806300940098256805701340c0806a8053036c22985a10591009623f80068027126c02182ee800f118c240802906d6004c01284950936010c0cc800f0bd200ac303833b033a053c28680b5000e0392015c4970052118c240839500cd00a60158075061a118c2f4814b0052168434180911b4e061c1a780828053052c015849500ea125c18684630bd200c404580710052167c0fa823501ce0cfc13040318056126424b830d02fa00c41ab8def022900c60a58075061a118c018826901062b240fa81fc80631264015849708c6120402186170b3e0eb4564825f05fa03e2015c4630902126424a849b008601d40078497061a0bc4005802b029e051c018805b075a01c4564819102fa097c05184050e0e0bf428681a70b76023c22e888880b7125424d830d08c6168404880770322020a018c499092a003c32682e48057125424c800b0252053c59c402788a221d2007c4990016003c0ee800f0936055424a8603092e010c1868463004e0bc401880a3072e02240d3810f00b632ec1658099090232cc066809502660d9c61c8bc3017e2dc4133802b090a32f204cc47f011f02b409d8124811316840488415189a0e441fa40318062003c044808f092a180c24b84630bd2114c6d381691c0e112407e8331072202e2047c00f092a125c044845301b616840488da708fe0b22044c00f092a2ce46d3847f1899009e24b8027022900c6007849b092a125c18685e9004202a43ad87fb0f8e3794412884b175e147c013812315d6110441f8807070e045a007c49b001e180c02181d6801f125424b804305e20724075809900860bc424a81c901d60304007849706fa01d424a82510062054458f40318bd2118c342803105aa0382007c495092e118c0078013013216841d1808f08322b2404482c8818312540d78b1e8133114c0d38c568107350413440738052094438c4043892e010a038c1930901019e24c80e080a7002c33a40438086126408a40438936019c2cf830d043a010c08e82550a99010e186859f055e0d4424d806700a614cc23180830c1637bc021861105bd019e15783510a82014c2318499061a01c4033848080e315042cf85e903f201c4039406780a6125c033849905e60abc1a8854108c6020c2cf860b061a17a4071807102820b7c6ee8de3014202d40ab81bd01820512029c4970bd2182c1578463010604f408e83510b3e0c3404c848100a6087412a4099861a17a4157846301060d4429985310b3e0e3c04c829f017a089204cc5e90c160abc2318083027a04741a88533023614c42cf830d071e0a7c06983d701ea1d6c5ed81d3013209ea02dc05b018632ea07bc3590c9903d601487c7020903ae0d281a881d309fc03540e786de006a072c0a9018e0e4a035c0e700d603a424f886a80d70394035857710d901ae07280eb0eaa01aa075c583006d03a6287801b09ce2142073c00b10dd039606b849f0006126406bc00b10bd034e29781e281a317a42e440c187820ac2037c483038d01ae29785e70b3e196406082c5038a0abc037405f80162482024c30f0b2a0814548403f93da0a5c4aa4037807e288c0c48036807f143c0018189093228b201bc49f145900ce00580cf134100be01781f3052e09240198165057d00ce68786c102c6017a017c1f30d521aac68086c502c20afa013c5e71799001624a800b004e00fc24f802f041216cc27d8643047205bc5d3846b045e066c01986a702ea03cc024849f174e00bc10484fb0c8608e40b785b3004e08bc0cd80330d4e05d405b80d309a201ac01b822705ea0bb46c08acb1ba60012013cd29005e05bc27d864303a208e4300803f044e01240cd82f5174e08242d980b701ae002c17e820b02da01ac01b849f07de20dc267802700260344353817501e61cbc56540d18bce186c05780d100b209945668ad3158e07fc11f80f6807f00dc017816f0c022e9c01f8bea806f12840ee802f006e14bc300806b05ce042201bc4fb0dc200bc10484a10582039c0ee806b020a042401b85e908ca039400240e7894213ec6bd84d5029e0422072c02f041216cc27d864304722e9c117819b0066073c07240d781ae036c35340e58dae0884256810c805f180c07284fb005e09f2072cd290e2a10d42dc8435174e028416c40dd8932006206cc6450ed903560058863093e002c43180cf8932000a062c24f0005030e19a8886818314442a34099814e02a42df407d90ea01f442940878c160b72041c5e70d2d01760a785a9047a086411583df01320c1a00ac179007a) (q (ReplayFast.packedGroup 6 0x37bc277864d0106026428e803d02f2021405b823315a200cc183830500e617842ed827505020a2c05183df000e020404a82eb146e027465240278002009a024c30f009201c203bc4dd011d01262cf804b009101c600f806101620c3c02983831bde011403880770c6618bc31680c9060a0c0c11582330bc20aac2ef80b7014602141ef8431046205ec0ef81e101de02040f582bd0a5a166a022c053061e0104021802f00f217741bc8044809302c403e40458b3e01cc0fa80450a95010602980ac8073012404883150b42014c0bd81690376147401c802f0082313205cc04f014502d62d4806880fb136c26f807c805f134c01740ad89aa00ba051c4d7005d027e1f5802e813313e4017408389fa00ba03bc50b005d01c6284802e80a7053c017404f88e200ba01dc46b005d009624b8024802b187400a4033861e01c2015c04f0075007e481801f010600ac274807680571254019801f09ca020a00fc0b10013028c04f858300aa02640158053093a007c00440a3892a014e0018053092e00240518203003d028e02a8003092e01ee2c0800880eb16840254071856e03fa030c06100ea0004030807100f501d6051807b00ea006a051c06100e3139c24a807080eb1254030c06100ea00bc0f3800280eb137403a400b801604d202dc00b00b501560058054813f002c265400580160012040c00b010101660058058813b002c22b40998016145a04ac00b059d023e0058a448113002c4de40838016263203fc00b13e901f60058a5880f7002c47840778016265203ac00b150d01c60058aac80df002c4e4406b8016258a034c00b14c5019e0058a8880cb002c4934063801624ca030c00b05d1017e36380b680bb190c187805d065e0cb404e405d84ba18f411c809e80870c6c017403f83ce00ba013c0570005009622485a100860c340558235004e313401f80db0049009e1c8802680af02f424e805680b713741944057893e045202ac05700b601541684057805e2cbc26e805680ab125402d805511d5016e0f3800f0035015e24a8a7c80ab13ac53e40278746015200ec01d004d004e00e8012809b0074088404b803a3532024c01d0095011e00e841a808700746ba403f803a096201cc01d0a4900de00e861e80230074157801b1aea0244326860504da0042017c0dd005d00c600e8060805f002c017812b167100be1b08a97005e0e640188008805f00bc1b08a97160602c401b85df0a6214cc024403786c22ddc54b40318b1e24e2017c02f092a03740058b1e805f002c06e8276805715a4011c58f0011007e2ba858b0101007600e85e9004500762f285e702290046013850080130024067849f0013002c4c180090022007c4618001040d00460048a11003e230c00880ef09ca137c1038a27030a2882008c011007e25540048a11003e230c20782bf09be1ad46878a210d561b04122801d04560c5c0324009803e230c187801113da002451c802b006e00bc018814f069a05a451a80ef0346017437f87031a021b24683833904c626d2018c02f003e230c51084dd0002286a017c02b0022011a015c01f1186002400886650c9a079c008801f11860024332864d144213740154009861e002405882010035007e27581071435004600888c3003e00440ac401f89d6286a008c0110036289c26d8a21003e35e2015c49514350046325801100562552008c495143600444da81c10626260c02f80f100f613740bc814f144100460e0864b062636a418e8713043604040a5849502ba05f4085801101da00ae0af8114803f13dc28185050a0e289c00f814f00ae070c02840299bce1dba013c72105b5006600c800b13f500862f086b0803b0cdc4f64013861e3532003c37306f615aa002c0051102001c009833d1105004e00280290162006a002c00510ea0074009814f0b9e004e14380058026001443382e30041004e002886700260084013806d1105009e0e083130c9611242d085d3012209ac6d3829b007208a4184836880430014433830b073a214c07484a90055004e00288670062004c07780210b42009c07985e900c5009e04886628043008437c86b900260014433803103d6035401380f301a2094c6d4872710c9009e43a801301de001443381c117d6009a009c1eb01aa004c3ef80208027001443380310622192c127887909760c4432581c10026369a010c02f1106221c0f58875031a0082018c1fb005f07ac0028867008603bc02d8d01061601341ce8861006208b4017405b81aa016c2f381eb000a219c185839d00c6150c29f82b90e4e0aac432831d1b521a2c3b9824b03b2040414280d71a7e01f40344063800a0904433405b8086179c00288670b3e018406880f2808707ac06a84cd000a219c02183110b3e179c00283d910cd013600280bd10cd010e0f5800510ce2184185839d00620704017807b092a188a017c00510ce070439986a9110e091c124822b052236a406c810110ca222418b807e804f137c43e4005800a21f401384dd10f1009e002887d09b612544404005804e222400281dd0599009e01388530056013431080d50086220c0138853005e21841868333068a093a026c031004f079c18786210666193401380c50035010e310833300520d7c0f380288063214c2768874805713ac43c402990a60b342758021892a21e200ec4ed10a5) (ReplayFast.packedGroup 5 0x1ba000400280088003002400580030036000401f859d0071000600380010511001e24c80088007001c00184dd0019001e002800f1876001c1a2400b800a0042001c063000e019c002806b061e0a5400580810be616ac00180310032235400b831700de0abc1808de3010d002e0318023001a002c0028569002301b402a400d80a60032007c03100350036003800f00f2026c05280a701520034020803100a1003e002830f001e17742ef85d7008d003e007803b0145003e007801100620c3c01b8007000a004c01780930a3a05e401e8015060e009c12880a1013e025a00ac30f04e633fc04f81830499004e0078011000a0c3c2f0804f060e33c454883ef046e02cc67f812700aa05e40ad854a80230264019400f800a006a003c005061e012c00d4005801e0074002830f116a014c003804300a9003e00e800506ca08d418788b502960abc302802b054a0cac2d08075002201340104005803a00141878075001d00160008003003a13fc000801d000e003c321801f065e015418780290c0618dc00281bf04b605da002c01d003e0c8c01282f1000a003c32186030c6e0c3c0148013065e0cb40038527015e10bc02c83a9006a005402e812f01750096250800e80430074187804b01920094001401f803a0004016401d8042003c02b801f05fa014c0a3800700aa00740ed8e070087137c2c18064803b008400f82fb001e015c17e8053028e0034193860b0086015c2d080911c0e007417c839b0271010e010805309be003c24a802100ee014a00fc00f092a007c09f8233046a008402984df09ba00840a58147001e015c006800700aa023c046807a803f0084029800f00ae0abc17f801f08c2019c00c806f09be130404781131c4d007e0078007003e008417f82af0556014c02a804300c21ccc02b852b09be011405581eb05721abc26e865100ce17d4037404580d202d403f86610111010e003801f00420bfc15782ab00a6015468080610a560ae426f81eb015601a432780888043003c24a8021000e016a01cc4df00ed00860108033807600ba010c00f00ae0034187803902f2010c0da81bf013200cc13780210145010e1878305060608cc2f08127013200ba01cc00f00ae0034187808b010a00e404c80430106017a021c00f00ae003404580390132021418781a1006609bc05c82d28073010c017804f00e500ce0078057001a001c0198055061e02644e28275034210c4137837b016e1ac414585db0ad605da019c039001d001e058800700fa001c05884df09ba12540474027861e0c1c18281a11b61001e0248027001a01841878053008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21486 : (runProg 6 (evenMask 217) (s21486,get4 s21486 0) p21486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h84 h90 h93 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21486 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5630,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1951,(R Z7132 u28 28),Z1951,Z1951⟩,(R u121 Z3055 121)⟩,⟨⟨Z269,Z4887,Z269,Z269⟩,⟨(R u71 Z1163 71),(R Z5779 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u110 110),(R Z7578 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3422⟩,⟨⟨Z479,(R (R Z5078 u84 84) u90 90),Z479,Z479⟩,⟨(R (R u93 Z1495 93) u125 125),Z6743,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2435,Z3806⟩,⟨⟨(R u7 Z710 7),(R Z5357 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1713,Z6858,Z1713,Z1713⟩,(R u56 (R u52 Z2678 52) 56),Z4116⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z980 52),Z5685,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1990 7),(R Z7252 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3211⟩,⟨⟨(R u71 Z321 71),(R Z4942 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5838,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z7688 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3521⟩,⟨⟨Z546,(R Z5136 u84 84),Z546,Z546⟩,⟨(R u93 Z1582 93),Z6766,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u108 Z2498 108),Z3861⟩,⟨⟨(R u71 Z751 71),(R Z5401 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z6895,Z1755,Z1755⟩,(R u126 Z2818 126),(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4696 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5712,Z1082,Z1082⟩,⟨(R u56 Z2042 56),Z7396,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z339 7),Z4996,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨(R u46 Z2296 46),Z7777,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3615⟩,⟨⟨Z593,(R Z5176 u84 84),Z593,Z593⟩,⟨Z1637,Z6795,Z1637,Z1637⟩,Z2596,Z3976⟩,⟨⟨Z800,Z5465,Z800,Z800⟩,⟨Z1818,(R Z6995 u28 28),Z1818,Z1818⟩,(R u56 Z2888 56),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4782,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1124,(R Z5748 u117 117),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z7467,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨(R u1 Z398 1),Z5037,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1426,Z6719,Z1426,Z1426⟩,(R u62 (R u46 Z2358 46) 62),Z3668⟩,⟨⟨(R u46 Z665 46),(R Z5273 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1657,Z6826,Z1657,Z1657⟩,(R Z2660 u116 116),Z4026⟩,⟨⟨(R u65 Z851 65),Z5502,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z7061,Z1879,Z1879⟩,(R u121 Z2963 121),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4558,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z5653,Z940,Z940⟩,⟨Z1957,Z7152,Z1957,Z1957⟩,(R u121 Z3059 121)⟩,⟨⟨Z289,Z4903,Z289,Z289⟩,⟨(R u71 Z1171 71),Z5788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7590 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3428⟩,⟨⟨(R Z489 u90 90),(R Z5090 u84 84),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6749,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2441,Z3826⟩,⟨⟨(R u7 Z720 7),(R Z5367 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,Z6866,Z1726,Z1726⟩,(R u52 Z2682 52),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4652,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z989 52),Z5693,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2007 71),Z7273,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z326 71),Z4956,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5843 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 Z2279 108),Z7713,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3530⟩,⟨⟨Z557,(R Z5149 u84 84),Z557,Z557⟩,⟨(R u93 Z1591 93),Z6772,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2507,Z3868⟩,⟨⟨Z774,(R Z5407 u90 90),Z774,Z774⟩,⟨Z1759,Z6923,Z1759,Z1759⟩,(R u56 Z2827 56),(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4714 u117 117),Z88,Z88⟩,⟨(R (R Z1102 u30 30) u54 54),Z5725,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2058,Z7415,Z2058,Z2058⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z344 7),(R Z5008 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,Z6074,Z1369,Z1369⟩,⟨(R u46 Z2304 46),Z7803,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3619⟩,⟨⟨Z629,(R Z5192 u84 84),Z629,Z629⟩,⟨Z1642,Z6806,Z1642,Z1642⟩,(R Z2610 u116 116),Z3984⟩,⟨⟨Z807,Z5471,Z807,Z807⟩,⟨(R u52 Z1824 52),Z7017,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z2945 57),(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z194,Z4841,Z194,Z194⟩,⟨Z1128,Z5763,Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z7491 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3372⟩,⟨⟨(R u65 Z422 65),(R Z5043 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6726,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u62 (R u46 Z2365 46) 62),Z3756⟩,⟨⟨Z680,(R Z5288 u117 117),Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z6839 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2664 u116 116),(R Z4052 u84 84)⟩,⟨⟨Z859,Z5591,Z859,Z859⟩,⟨Z1899,Z7071,Z1899,Z1899⟩,(R u126 (R u121 Z2997 121) 126),Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),Z5661,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1966,Z7185,Z1966,Z1966⟩,(R u108 Z3116 108)⟩,⟨⟨Z293,(R Z4914 u84 84),Z293,Z293⟩,⟨Z1182,Z5822,Z1182,Z1182⟩,⟨(R u107 Z2230 107),Z7612,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3446⟩,⟨⟨Z493,(R Z5117 u84 84),Z493,Z493⟩,⟨(R u126 Z1541 126),Z6753,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u46 Z2458 46),Z3833⟩,⟨⟨(R u71 Z733 71),(R Z5375 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6885,Z1743,Z1743⟩,(R u52 Z2686 52),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1047 u29 29),Z5700,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2016 71),Z7295,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3246⟩,⟨⟨(R u71 Z330 71),Z4981,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),Z5852,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2283 108),(R Z7742 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3564⟩,⟨⟨(R u108 Z579 108),(R (R Z5153 u84 84) u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1604,Z6782,Z1604,Z1604⟩,(R u121 Z2541 121),Z3882⟩,⟨⟨Z783,Z5447,Z783,Z783⟩,⟨Z1764,Z6937,Z1764,Z1764⟩,Z2868,Z4208⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5731,Z1108,Z1108⟩,⟨Z2074,Z7437,Z2074,Z2074⟩,Z3319⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1381,Z6322,Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z7847,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3645⟩,⟨⟨(R u93 Z644 93),Z5250,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1649,Z6812,Z1649,Z1649⟩,(R u52 Z2619 52),Z3998⟩,⟨⟨(R u1 Z814 1),Z5486,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z7043 u28 28),Z1831,Z1831⟩,(R u121 Z2949 121),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4851,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z5768,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7504,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨Z452,(R Z5052 u117 117),Z452,Z452⟩,⟨(R Z1445 u84 84),Z6734,(R Z1445 u84 84),(R Z1445 u84 84)⟩,Z2404,Z3775⟩,⟨⟨Z690,Z5301,Z690,Z690⟩,⟨(R u65 Z1695 65),(R Z6843 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2670 52),Z4072⟩,⟨⟨Z879,Z5600,Z879,Z879⟩,⟨(R Z1921 u117 117),Z7079,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3022 57),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4624,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z5667,Z973,Z973⟩,⟨(R Z1976 u110 110),Z7222,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z317 7),Z4925,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1200 56),Z5827,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7626,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3500⟩,⟨⟨Z522,(R Z5130 u84 84),Z522,Z522⟩,⟨Z1560,Z6758,Z1560,Z1560⟩,(R u108 Z2487 108),Z3854⟩,⟨⟨(R u71 Z742 71),(R Z5391 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z6889,Z1750,Z1750⟩,(R (R Z2743 u54 54) u61 61),(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),Z5707,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),(R Z7357 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z335 7),Z4991,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5864 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),(R Z7753 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3570⟩,⟨⟨(R u108 Z588 108),(R Z5170 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6788,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2556 u117 117),Z3915⟩,⟨⟨Z796,Z5456,Z796,Z796⟩,⟨(R u107 Z1799 107),Z6964,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R Z2874 u117 117) u120 120),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z5736,Z1116,Z1116⟩,⟨(R Z2080 u120 120),(R Z7452 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3333⟩,⟨⟨(R u71 Z369 71),Z5020,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,Z6715,Z1390,Z1390⟩,(R Z2347 u125 125),Z3661⟩,⟨⟨Z654,Z5261,Z654,Z654⟩,⟨Z1653,Z6818,Z1653,Z1653⟩,Z2651,Z4010⟩,⟨⟨(R u65 Z843 65),Z5493,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z7055,Z1857,Z1857⟩,(R u121 Z2956 121),Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),Z5773,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2154 46),Z7516,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3386⟩,⟨⟨Z462,(R Z5066 u84 84),Z462,Z462⟩,⟨(R u93 Z1484 93),Z6739,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2429,Z3783⟩,⟨⟨(R Z702 u110 110),(R Z5321 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1703 65),Z6851,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 Z2674 52),Z4084⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5610,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,Z7100,Z1925,Z1925⟩,(R u121 Z3045 121),Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4530,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,(R Z5634 u117 117),Z922,Z922⟩,⟨Z1953,Z7138,Z1953,Z1953⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z270,Z4892,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5781,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7581,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3424⟩,⟨⟨Z484,(R (R Z5082 u84 84) u90 90),Z484,Z484⟩,⟨(R (R u93 Z1496 93) u125 125),Z6745,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u107 Z2438 107),Z3809⟩,⟨⟨(R u7 Z714 7),(R Z5361 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1714,Z6860,Z1714,Z1714⟩,(R u56 (R u52 Z2679 52) 56),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z5687,Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z7256 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3231⟩,⟨⟨(R u71 Z322 71),(R Z4945 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5839 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7692 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3524⟩,⟨⟨Z547,(R Z5138 u84 84),Z547,Z547⟩,⟨(R u93 Z1583 93),Z6767,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u108 Z2499 108),Z3863⟩,⟨⟨Z758,(R Z5402 u90 90),Z758,Z758⟩,⟨Z1756,Z6900,Z1756,Z1756⟩,(R (R Z2821 u117 117) u120 120),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4702,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5713 u117 117),Z1088,Z1088⟩,⟨(R u56 Z2044 56),(R Z7401 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z340 7),Z5000,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R Z5990 u28 28),Z1358,Z1358⟩,⟨(R u46 Z2297 46),Z7790,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3616⟩,⟨⟨(R Z620 u29 29),(R Z5178 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,(R Z6796 u28 28),Z1638,Z1638⟩,Z2605,(R Z3978 u84 84)⟩,⟨⟨Z802,Z5466,Z802,Z802⟩,⟨Z1819,(R Z6996 u28 28),Z1819,Z1819⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z189,(R Z4797 u90 90),Z189,Z189⟩,⟨Z1125,Z5752,Z1125,Z1125⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7468,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3352⟩,⟨⟨(R u65 Z415 65),(R Z5038 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,Z6720,Z1427,Z1427⟩,(R u62 (R u46 Z2360 46) 62),Z3712⟩,⟨⟨(R u46 Z667 46),Z5275,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1658,(R Z6829 u28 28),Z1658,Z1658⟩,(R Z2661 u116 116),Z4030⟩,⟨⟨(R u65 Z853 65),(R Z5505 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z7067,Z1893,Z1893⟩,(R (R u121 Z2964 121) u125 125),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4562,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z5655,Z943,Z943⟩,⟨Z1960,Z7153,Z1960,Z1960⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z290,(R Z4909 u84 84),Z290,Z290⟩,⟨(R u71 Z1172 71),Z5817,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7592 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3430⟩,⟨⟨(R Z490 u90 90),(R Z5091 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6750,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2443,Z3827⟩,⟨⟨(R u7 Z722 7),(R (R Z5369 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z6868,Z1729,Z1729⟩,(R u56 (R u52 Z2683 52) 56),(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5694 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2010 71),Z7275,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4959,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5845,Z1235,Z1235⟩,⟨(R u108 Z2280 108),(R Z7734 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3531⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5150 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1592 93),Z6773,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u57 Z2512 57),Z3875⟩,⟨⟨Z777,(R Z5410 u90 90),Z777,Z777⟩,⟨Z1760,Z6925,Z1760,Z1760⟩,(R u56 Z2830 56),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4716 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5726,Z1103,Z1103⟩,⟨Z2061,Z7416,Z2061,Z2061⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z361 71),Z5010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R Z6130 u28 28),Z1372,Z1372⟩,⟨Z2310,Z7822,Z2310,Z2310⟩,Z3620⟩,⟨⟨(R u93 Z631 93),(R Z5206 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1643,Z6807,Z1643,Z1643⟩,Z2611,(R Z3986 u90 90)⟩,⟨⟨Z808,Z5481,Z808,Z808⟩,⟨Z1825,Z7038,Z1825,Z1825⟩,(R u57 Z2946 57),(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4842,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5764 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7496,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3373⟩,⟨⟨(R u65 Z424 65),Z5045,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6731,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 (R u46 Z2367 46) 62),Z3757⟩,⟨⟨Z683,Z5290,Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z6840 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2665,Z4056⟩,⟨⟨Z864,Z5592,Z864,Z864⟩,⟨Z1902,(R Z7072 u28 28),Z1902,Z1902⟩,Z3018,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4584,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),Z5664,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1971 u110 110),(R Z7192 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3119 u116 116)⟩,⟨⟨Z294,(R Z4915 u84 84),Z294,Z294⟩,⟨Z1193,Z5823,Z1193,Z1193⟩,⟨(R u107 Z2241 107),Z7613,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3447⟩,⟨⟨Z514,(R Z5125 u84 84),Z514,Z514⟩,⟨(R u126 Z1542 126),(R Z6754 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2479 u44 44) u64 64),Z3835⟩,⟨⟨(R u71 Z736 71),(R (R Z5378 u90 90) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z6886,Z1744,Z1744⟩,Z2735,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1051 93),Z5701,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2018 71),Z7298,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3247⟩,⟨⟨(R u71 Z331 71),Z4984,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5855,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2284 108),(R Z7743 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3566⟩,⟨⟨Z583,(R Z5155 u84 84),Z583,Z583⟩,⟨Z1606,(R Z6783 u28 28),Z1606,Z1606⟩,(R u121 Z2542 121),Z3883⟩,⟨⟨Z787,Z5448,Z787,Z787⟩,⟨Z1788,Z6939,Z1788,Z1788⟩,Z2869,Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4749,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,Z5732,Z1109,Z1109⟩,⟨(R Z2077 u120 120),(R Z7445 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3322⟩,⟨⟨(R u71 Z365 71),Z5016,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,Z6502,Z1384,Z1384⟩,(R (R Z2344 u110 110) u125 125),Z3647⟩,⟨⟨Z647,Z5251,Z647,Z647⟩,⟨Z1650,Z6813,Z1650,Z1650⟩,(R u52 Z2620 52),Z4002⟩,⟨⟨(R u1 Z817 1),Z5488,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1834 52),Z7046,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2952 121),Z4322⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4852,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z5769,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z7512 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨Z453,(R Z5053 u117 117),Z453,Z453⟩,⟨(R (R Z1446 u84 84) u90 90),Z6735,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R Z2423 u43 43),Z3776⟩,⟨⟨Z695,Z5305,Z695,Z695⟩,⟨(R u65 Z1698 65),(R Z6845 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u56 (R u52 Z2671 52) 56),Z4074⟩,⟨⟨Z882,Z5601,Z882,Z882⟩,⟨(R Z1922 u117 117),Z7081,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3029 57),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4626,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z974 52),Z5670,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1981 7),Z7224,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z318 71),(R Z4933 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5830,Z1210,Z1210⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7636,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3505⟩,⟨⟨(R u107 Z529 107),(R Z5131 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1574 u29 29),Z6759,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2489,Z3858⟩,⟨⟨(R u71 Z745 71),(R (R Z5393 u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,Z6890,Z1751,Z1751⟩,(R (R Z2744 u54 54) u61 61),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4676,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5709,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z7367,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z336 7),Z4992,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5868,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),(R Z7754 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3572⟩,⟨⟨(R u108 Z590 108),(R Z5172 u84 84),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6790,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2560,Z3931⟩,⟨⟨Z797,Z5457,Z797,Z797⟩,⟨(R u107 Z1805 107),Z6985,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2875 u117 117) u120 120),(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4762 u84 84),Z141,Z141⟩,⟨Z1118,Z5737,Z1118,Z1118⟩,⟨(R Z2081 u120 120),Z7454,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3335⟩,⟨⟨(R u71 Z370 71),Z5029,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,Z6716,Z1391,Z1391⟩,(R u62 (R u46 Z2351 46) 62),Z3663⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨Z1654,(R Z6819 u28 28),Z1654,Z1654⟩,Z2652,Z4012⟩,⟨⟨(R u65 Z845 65),Z5497,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),Z7056,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2957 121),Z4362⟩⟩,⟨⟨⟨Z247,Z4877,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z5775 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7547,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3388⟩,⟨⟨Z467,(R Z5071 u84 84),Z467,Z467⟩,⟨(R u93 Z1485 93),Z6740,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2430,Z3801⟩,⟨⟨(R Z703 u110 110),(R Z5325 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),Z6853,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2675 52),Z4096⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5615,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1928,Z7104,Z1928,Z1928⟩,(R u121 Z3046 121),Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4536,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z5636,Z926,Z926⟩,⟨Z1954,Z7142,Z1954,Z1954⟩,(R u121 Z3057 121)⟩,⟨⟨Z287,Z4896,Z287,Z287⟩,⟨(R u71 Z1167 71),Z5782,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7583,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3425⟩,⟨⟨(R Z487 u90 90),(R (R Z5083 u84 84) u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6747,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u107 Z2439 107),Z3821⟩,⟨⟨(R u7 Z716 7),(R Z5363 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,Z6863,Z1723,Z1723⟩,(R u52 Z2680 52),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z983 52),Z5688,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u7 Z1993 7),Z7262,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z4950 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1232 u120 120),Z5841,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7696 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3527⟩,⟨⟨Z548,(R Z5141 u84 84),Z548,Z548⟩,⟨Z1586,Z6768,Z1586,Z1586⟩,Z2500,Z3864⟩,⟨⟨Z770,(R (R Z5404 u90 90) u117 117),Z770,Z770⟩,⟨Z1757,Z6919,Z1757,Z1757⟩,Z2825,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4704,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5715,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),Z7404,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z342 7),Z5002,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z6002,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2299 46),Z7798,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3617⟩,⟨⟨Z621,(R Z5181 u84 84),Z621,Z621⟩,⟨Z1639,Z6799,Z1639,Z1639⟩,(R Z2607 u116 116),(R Z3980 u84 84)⟩,⟨⟨Z805,Z5468,Z805,Z805⟩,⟨(R u52 Z1821 52),Z7002,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2939 57),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4811,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1126,Z5761,Z1126,Z1126⟩,⟨(R u121 Z2115 121),Z7469,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353⟩,⟨⟨(R u65 Z418 65),Z5040,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1430,(R Z6721 u28 28),Z1430,Z1430⟩,(R u62 (R u46 Z2362 46) 62),Z3715⟩,⟨⟨(R u46 Z670 46),Z5285,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u1 Z1663 1),Z6832,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2662 u116 116),Z4042⟩,⟨⟨(R u65 Z854 65),Z5508,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z7069,Z1894,Z1894⟩,(R u126 (R u121 Z2992 121) 126),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z5656,Z958,Z958⟩,⟨Z1962,Z7155,Z1962,Z1962⟩,Z3071⟩,⟨⟨Z291,(R Z4910 u84 84),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z5819 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7596 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3437⟩,⟨⟨(R Z491 u90 90),(R Z5092 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6751,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2451,Z3829⟩,⟨⟨(R u7 Z723 7),(R Z5371 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z6869,Z1734,Z1734⟩,(R u56 (R u52 Z2684 52) 56),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u29 29),Z5696,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2012 71),Z7286,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3243⟩,⟨⟨(R u71 Z328 71),(R Z4962 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R Z5848 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2281 108),(R Z7736 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3534⟩,⟨⟨Z575,(R Z5151 u84 84),Z575,Z575⟩,⟨(R u93 Z1594 93),Z6779,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u57 Z2518 57),Z3880⟩,⟨⟨Z779,(R Z5417 u90 90),Z779,Z779⟩,⟨Z1761,Z6933,Z1761,Z1761⟩,Z2836,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4730,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5728 u117 117),Z1105,Z1105⟩,⟨Z2069,Z7418,Z2069,Z2069⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z362 71),Z5013,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,Z6138,Z1373,Z1373⟩,⟨Z2336,Z7824,Z2336,Z2336⟩,Z3635⟩,⟨⟨Z632,Z5245,Z632,Z632⟩,⟨Z1644,(R Z6808 u28 28),Z1644,Z1644⟩,(R Z2612 u116 116),(R Z3988 u90 90)⟩,⟨⟨Z809,Z5482,Z809,Z809⟩,⟨(R u52 Z1828 52),Z7040,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2947 57),(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4844,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z5766,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7500,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3375⟩,⟨⟨Z436,(R Z5047 u117 117),Z436,Z436⟩,⟨(R Z1443 u90 90),Z6732,(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u62 (R u46 Z2368 46) 62),Z3762⟩,⟨⟨Z686,(R Z5294 u117 117),Z686,Z686⟩,⟨(R u65 Z1692 65),(R Z6841 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u56 (R u52 Z2667 52) 56),(R Z4058 u90 90)⟩,⟨⟨Z875,Z5596,Z875,Z875⟩,⟨Z1908,Z7073,Z1908,Z1908⟩,(R u57 Z3019 57),Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4586,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,Z5665,Z969,Z969⟩,⟨(R Z1974 u110 110),Z7195,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3200 126)⟩,⟨⟨Z295,(R Z4916 u84 84),Z295,Z295⟩,⟨(R u56 Z1195 56),(R Z5824 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7617,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3470⟩,⟨⟨(R Z515 u43 43),(R Z5127 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1546 126),Z6756,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u108 Z2485 108),Z3837⟩,⟨⟨(R u71 Z739 71),(R Z5380 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,Z6887,Z1746,Z1746⟩,(R (R Z2740 u54 54) u61 61),(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1054 93),(R Z5703 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2019 71),Z7300,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3257⟩,⟨⟨(R u71 Z332 71),(R Z4987 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5858 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2285 108),(R Z7749 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3568⟩,⟨⟨Z584,(R Z5156 u84 84),Z584,Z584⟩,⟨Z1614,Z6785,Z1614,Z1614⟩,(R u121 Z2547 121),Z3884⟩,⟨⟨Z788,Z5452,Z788,Z788⟩,⟨(R Z1791 u43 43),Z6948,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z2872 u117 117) u120 120),Z4236⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4756 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,Z5733,Z1112,Z1112⟩,⟨Z2078,(R Z7446 u28 28),Z2078,Z2078⟩,Z3326⟩,⟨⟨(R u71 Z367 71),(R Z5017 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,Z6713,Z1388,Z1388⟩,(R (R Z2345 u110 110) u125 125),Z3649⟩,⟨⟨Z652,Z5256,Z652,Z652⟩,⟨Z1651,Z6815,Z1651,Z1651⟩,(R u52 Z2623 52),Z4004⟩,⟨⟨(R u1 Z823 1),(R Z5490 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 Z1837 52),Z7048,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2953 121),Z4330⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4857,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5770 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z7513,Z2136,Z2136⟩,Z3382⟩,⟨⟨Z456,(R Z5063 u84 84),Z456,Z456⟩,⟨(R u93 Z1476 93),Z6737,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R Z2426 u43 43),Z3778⟩,⟨⟨(R Z700 u110 110),Z5312,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1700 65),(R Z6847 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u56 (R u52 Z2672 52) 56),Z4076⟩,⟨⟨Z897,Z5606,Z897,Z897⟩,⟨(R Z1923 u117 117),Z7084,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3031 57),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4628,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5680,Z976,Z976⟩,⟨(R u7 Z1984 7),(R Z7238 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z319 71),Z4935,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5833 u117 117),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7668,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3517⟩,⟨⟨(R u107 Z535 107),(R Z5132 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1580 93),Z6761,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2490,Z3859⟩,⟨⟨(R u71 Z746 71),(R Z5395 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z6892,Z1752,Z1752⟩,(R u126 Z2815 126),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5710,Z1077,Z1077⟩,⟨Z2030,Z7378,Z2030,Z2030⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z337 7),Z4994,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5871 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2294 108),(R Z7760 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3611⟩,⟨⟨(R u108 Z591 108),(R Z5173 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1633,Z6793,Z1633,Z1633⟩,(R (R Z2585 u54 54) u58 58),Z3947⟩,⟨⟨Z798,Z5462,Z798,Z798⟩,⟨(R u107 Z1808 107),Z6991,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z2876 u120 120),(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4763 u84 84),Z161,Z161⟩,⟨Z1119,Z5741,Z1119,Z1119⟩,⟨(R Z2082 u120 120),Z7461,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3337⟩,⟨⟨(R u1 Z389 1),Z5034,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z6717,Z1392,Z1392⟩,(R u62 (R u46 Z2354 46) 62),Z3665⟩,⟨⟨(R u46 Z661 46),Z5269,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1655,Z6822,Z1655,Z1655⟩,Z2655,Z4018⟩,⟨⟨(R u65 Z847 65),Z5498,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1867 u116 116),(R Z7058 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2961 121),Z4364⟩⟩,⟨⟨⟨Z267,Z4881,Z267,Z267⟩,⟨(R u71 Z1158 71),Z5777,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z7571,Z2171,Z2171⟩,Z3390⟩,⟨⟨Z473,(R (R Z5076 u84 84) u90 90),Z473,Z473⟩,⟨(R u93 Z1487 93),Z6741,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2431,Z3803⟩,⟨⟨(R Z704 u110 110),(R Z5355 u90 90),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1706,Z6855,Z1706,Z1706⟩,(R u52 Z2676 52),Z4104⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5625,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,Z7121,Z1931,Z1931⟩,(R u121 (R u107 Z3047 107) 121),Z4510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z5652,Z938,Z938⟩,⟨Z1956,Z7145,Z1956,Z1956⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z288,(R Z4899 u117 117),Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z5784 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7588 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3427⟩,⟨⟨Z488,(R (R Z5086 u84 84) u90 90),Z488,Z488⟩,⟨(R (R u93 Z1498 93) u125 125),Z6748,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u107 Z2440 107),Z3823⟩,⟨⟨(R u7 Z719 7),(R Z5366 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,Z6864,Z1724,Z1724⟩,(R u52 Z2681 52),(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4650,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z986 52),Z5691,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u7 Z1995 7),Z7265,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z325 71),Z4954,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5842,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7698,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3528⟩,⟨⟨Z551,(R Z5146 u84 84),Z551,Z551⟩,⟨(R u93 Z1590 93),(R Z6769 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2504 u110 110),Z3866⟩,⟨⟨Z771,(R Z5406 u90 90),Z771,Z771⟩,⟨Z1758,Z6920,Z1758,Z1758⟩,(R u56 Z2826 56),(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5716,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2057,Z7412,Z2057,Z2057⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z343 7),Z5005,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,Z6070,Z1368,Z1368⟩,⟨(R u46 Z2300 46),Z7800,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3618⟩,⟨⟨(R u93 Z628 93),(R Z5185 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1641,Z6801,Z1641,Z1641⟩,(R Z2608 u116 116),Z3982⟩,⟨⟨Z806,(R Z5469 u117 117),Z806,Z806⟩,⟨Z1822,Z7009,Z1822,Z1822⟩,(R u57 Z2941 57),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4836,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1127,Z5762,Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z7490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u65 Z421 65),Z5041,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1439,Z6724,Z1439,Z1439⟩,(R u62 (R u46 Z2364 46) 62),Z3754⟩,⟨⟨Z679,Z5286,Z679,Z679⟩,⟨(R u1 Z1666 1),Z6834,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2663 u116 116),Z4046⟩,⟨⟨(R u65 Z856 65),Z5590,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,Z7070,Z1898,Z1898⟩,(R u126 (R u121 Z2996 121) 126),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),Z5657,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z7179,Z1963,Z1963⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z292,(R Z4911 u84 84),Z292,Z292⟩,⟨(R u71 Z1175 71),Z5821,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2228 107),Z7605,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3443⟩,⟨⟨(R Z492 u90 90),(R Z5097 u84 84),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6752,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2454,Z3830⟩,⟨⟨(R u7 Z725 7),(R Z5374 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1741,Z6871,Z1741,Z1741⟩,(R u56 (R u52 Z2685 52) 56),(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4658 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5698 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z7294,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3245⟩,⟨⟨(R u71 Z329 71),Z4979,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5849 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2282 108),(R Z7741 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3563⟩,⟨⟨(R u108 Z576 108),(R Z5152 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u93 Z1595 93),Z6780,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u121 Z2535 121),Z3881⟩,⟨⟨Z780,Z5446,Z780,Z780⟩,⟨Z1762,Z6934,Z1762,Z1762⟩,Z2851,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4732,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,Z5730,Z1106,Z1106⟩,⟨Z2071,Z7427,Z2071,Z2071⟩,Z3317⟩,⟨⟨(R u71 Z363 71),Z5014,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z6266,Z1375,Z1375⟩,⟨Z2339,Z7841,Z2339,Z2339⟩,Z3644⟩,⟨⟨(R u93 Z635 93),Z5248,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1646,Z6811,Z1646,Z1646⟩,Z2613,Z3990⟩,⟨⟨Z810,(R Z5484 u117 117),Z810,Z810⟩,⟨(R u52 Z1830 52),Z7042,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4847,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5767,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7501,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3376⟩,⟨⟨Z440,Z5049,Z440,Z440⟩,⟨(R (R Z1444 u84 84) u90 90),Z6733,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2401,Z3763⟩,⟨⟨Z689,Z5296,Z689,Z689⟩,⟨(R u65 Z1694 65),(R Z6842 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2668 52),(R Z4060 u90 90)⟩,⟨⟨Z877,Z5598,Z877,Z877⟩,⟨(R Z1920 u117 117),Z7075,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3020 57),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4622,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5666,Z971,Z971⟩,⟨(R Z1975 u110 110),Z7204,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨Z296,(R Z4919 u84 84),Z296,Z296⟩,⟨(R u56 Z1197 56),Z5826,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7622,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3471⟩,⟨⟨(R Z519 u43 43),(R Z5128 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,Z6757,Z1553,Z1553⟩,(R u108 Z2486 108),Z3841⟩,⟨⟨(R u71 Z740 71),(R Z5390 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1749,Z6888,Z1749,Z1749⟩,(R (R Z2741 u54 54) u61 61),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R Z5704 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),Z7309,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z333 71),Z4989,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5862,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u108 Z2286 108),(R Z7751 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3569⟩,⟨⟨(R u108 Z585 108),(R Z5165 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6786,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2548 121),Z3886⟩,⟨⟨Z795,Z5454,Z795,Z795⟩,⟨Z1797,Z6960,Z1797,Z1797⟩,(R (R Z2873 u117 117) u120 120),Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4757 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R Z5734 u117 117),Z1114,Z1114⟩,⟨(R Z2079 u120 120),(R Z7448 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3328⟩,⟨⟨(R u71 Z368 71),Z5019,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,Z6714,Z1389,Z1389⟩,(R (R Z2346 u110 110) u125 125),Z3651⟩,⟨⟨Z653,Z5258,Z653,Z653⟩,⟨Z1652,Z6817,Z1652,Z1652⟩,Z2632,Z4006⟩,⟨⟨(R u65 Z840 65),Z5492,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z7053,Z1845,Z1845⟩,(R u121 Z2955 121),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4860,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),Z5772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2141 46),Z7515,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3385⟩,⟨⟨Z459,(R Z5065 u84 84),Z459,Z459⟩,⟨(R u93 Z1481 93),(R Z6738 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u107 Z2428 107),Z3780⟩,⟨⟨(R Z701 u110 110),(R Z5320 u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1701 65),Z6849,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u56 (R u52 Z2673 52) 56),Z4082⟩,⟨⟨Z909,Z5609,Z909,Z909⟩,⟨Z1924,Z7096,Z1924,Z1924⟩,(R u57 Z3033 57),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4630,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 Z977 52),Z5681,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1986 7),(R Z7249 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z320 71),(R Z4940 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z5837,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7672,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3519⟩,⟨⟨Z540,(R Z5133 u84 84),Z540,Z540⟩,⟨(R u93 Z1581 93),Z6764,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u108 Z2497 108),Z3860⟩,⟨⟨(R u71 Z749 71),(R Z5397 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z6894,Z1754,Z1754⟩,(R u126 Z2816 126),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5711,Z1079,Z1079⟩,⟨(R u56 Z2036 56),Z7387,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z338 7),Z4995,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5958,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z7762 u28 28),Z2295,Z2295⟩,Z3613⟩,⟨⟨(R u108 Z592 108),(R (R Z5174 u84 84) u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1634,Z6794,Z1634,Z1634⟩,Z2593,Z3974⟩,⟨⟨Z799,Z5463,Z799,Z799⟩,⟨Z1814,(R Z6993 u28 28),Z1814,Z1814⟩,(R Z2877 u117 117),(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4766 u84 84),Z162,Z162⟩,⟨Z1123,Z5745,Z1123,Z1123⟩,⟨Z2083,Z7463,Z2083,Z2083⟩,Z3341⟩,⟨⟨(R u1 Z392 1),Z5036,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,Z6718,Z1393,Z1393⟩,(R u62 (R u46 Z2356 46) 62),Z3666⟩,⟨⟨Z663,Z5270,Z663,Z663⟩,⟨Z1656,Z6823,Z1656,Z1656⟩,Z2656,Z4022⟩,⟨⟨(R u65 Z849 65),Z5501,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7059,Z1871,Z1871⟩,(R u121 Z2962 121),Z4422⟩⟩,⟨⟨⟨Z268,Z4883,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5778,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2177 108),Z7577,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3413⟩,⟨⟨Z477,(R (R Z5077 u84 84) u90 90),Z477,Z477⟩,⟨(R u93 Z1490 93),Z6742,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u107 Z2433 107),Z3805⟩,⟨⟨(R u7 Z707 7),(R Z5356 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6856,Z1712,Z1712⟩,(R u56 (R u52 Z2677 52) 56),Z4114⟩,⟨⟨(R Z915 u90 90),Z5626,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,(R Z7131 u28 28),Z1937,Z1937⟩,(R u121 Z3048 121),Z4514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21486 ok21486)
