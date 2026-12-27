import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37147 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211583) (lf 108861986488346) (lf 155653)) (node (lf 88255274378863047984037892) (lf 1117019160754192486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 7896071256936496496698) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 8191102041038283653128) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 106507) (lf 3309935) (lf 7674737337554715590692) (lf 106507)) (node (lf 26941055082509) (lf 1008926169741606936) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173196812426) (lf 8855464081656258527296) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 892973) (lf 7305604284502109274124) (lf 892973) (lf 892973))) (node (node (lf 10134659219) (lf 136348502523928) (lf 909834889216999492) (lf 10134659219)) (node (lf 1080969475564863632) (lf 1080973869248479272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794259) (lf 9150612004428334268512) (lf 1794259) (lf 1794259)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 1279055281669750796) (lf 1116994970222805003) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 94905178124558541550665754) (lf 9150566939844758159404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999920078253867210) (lf 936857582399258694) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3342663) (lf 828759099197227040) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 136347495235608) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 43435608825923) (lf 8043744288718243676218) (lf 43435608825923) (lf 43435608825923)) (node (lf 56631493189671) (lf 104462731952136) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 94567463469188) (lf 3408249) (lf 909828290939273254) (lf 94567463469188)) (node (lf 1062946280693907596) (lf 1117021358502264856) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 8486484168583169130568) (lf 6376005711) (lf 6376005711)) (node (lf 13503516619794991923246) (lf 7010501415318493364236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 128652189450280) (lf 7453376422963449479230) (lf 1237015)) (node (lf 12013838485) (lf 1080989262411497512) (lf 12013838485) (lf 12013838485)) (node (lf 1613973) (lf 9127763976) (lf 1613973) (lf 1613973)) (node (lf 2023639) (lf 7453277320681902964756) (lf 2023639) (lf 2023639))) (node (node (lf 12819112095) (lf 963880280480464968) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 76974940848136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490073) (lf 7453340372176197894166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 7453376406470775062560) (lf 13221568645)) (node (lf 1400875) (lf 963870381587218456) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 9150593969139103825978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071983720075411622) (lf 122054918258696) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433759) (lf 9059893259) (lf 909828291207708714) (lf 1433759)) (node (lf 12819243183) (lf 900819985864507432) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 8855491107652069310536) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 909828289194442764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 1053936880133685292) (lf 130855172161606) (lf 18143619768341)) (node (lf 93696104730988573316399126) (lf 8855256905078282829868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650887) (lf 936831194120192022) (lf 16577650887) (lf 16577650887)) (node (lf 1007677) (lf 114359142055956) (lf 1007677) (lf 1007677))) (node (node (lf 6510092321) (lf 1117002666804314123) (lf 6510092321) (lf 6510092321)) (node (lf 12819325087) (lf 8265042165009354391606) (lf 12819325087) (lf 12819325087)) (node (lf 193520556818512) (lf 7305586267904576503816) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 6493974574551758274586) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3506533) (lf 6494019616045590200356) (lf 1630343)) (node (lf 129204361715875) (lf 1026926274868150296) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912455614601) (lf 8855337980866691924032) (lf 114912455614601) (lf 114912455614601)) (node (lf 129207851638955) (lf 6124994649384040972300) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 109960223064088) (lf 7453340386469849055280) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1080966172666970152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 132506252353737) (lf 9150639020528540401750) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 828744804740546580) (lf 958547) (lf 958547))) (node (node (lf 120409073868947) (lf 1053942375476805643) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076626847213796245654) (lf 8486367059599694495788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950537) (lf 101166076616740) (lf 16711950537) (lf 16711950537)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 1117012563415990362) (lf 11208532131) (lf 11208532131)) (node (lf 106115624272032) (lf 9150566945342316298294) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 6494019610548032061466) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548883) (lf 3326271) (lf 8781559990880253329434) (lf 548883)) (node (lf 11611185285) (lf 1117024658312331376) (lf 11611185285) (lf 11611185285)) (node (lf 4899512387) (lf 8486367067296275890234) (lf 4899512387) (lf 4899512387)) (node (lf 130307497681093) (lf 7674611221371986198536) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1155211) (lf 3441009) (lf 114360215797796) (lf 1155211)) (node (lf 90673421238059478307602444) (lf 1117012562409111576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436432397) (lf 9150620994035402981440) (lf 5436432397) (lf 5436432397)) (node (lf 16175177957) (lf 6051252709085342334988) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 100064886702120) (lf 909835988728627270) (lf 10403111059)) (node (lf 3691405331) (lf 1080981565829988392) (lf 3691405331) (lf 3691405331)) (node (lf 14430134467) (lf 9150666047623862812768) (lf 14430134467) (lf 14430134467)) (node (lf 958565) (lf 828750302298767380) (lf 958565) (lf 958565))) (node (node (lf 2214846491) (lf 900825483422728203) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 9150593961442522431532) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 999913474740699216) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 7453250300183650320406) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 96767761055776) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 900814488306286616) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 47834057990211) (lf 8855401027962940342330) (lf 47834057990211) (lf 47834057990211)) (node (lf 13208400242012121219142) (lf 8191237149027105013768) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 107763280150566) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090799) (lf 7453232280287582666764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 136348770959400) (lf 111063425695806) (lf 47832447000599)) (node (lf 11946721428) (lf 1117019159478976552) (lf 11946721428) (lf 11946721428)) (node (lf 47834326425623) (lf 720652914447876108) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 12349243412) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579355) (lf 981894679258415176) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 8633913996089433210934) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 6124985639985762959368) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 107762206408726) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 8191264183819008819232) (lf 11074183301)) (node (lf 58826892337187) (lf 864793387331960856) (lf 58826892337187) (lf 58826892337187)) (node (lf 8486466157489704943750) (lf 9150611983537613340730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 117656804573195) (lf 7453367404769078444074) (lf 1187857)) (node (lf 16040452267) (lf 1035927976698888232) (lf 16040452267) (lf 16040452267)) (node (lf 7583965263) (lf 8855419057754612645974) (lf 7583965263) (lf 7583965263)) (node (lf 1657386792527724592) (lf 7453367388276404027404) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1261025489527685140) (lf 864791193073483830) (lf 130855843250256) (lf 1261025489527685140)) (node (lf 105015777091751) (lf 7896044227642150830124) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 999883787524096026) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941725) (lf 6125012669280108625942) (lf 1941725) (lf 1941725))) (node (node (lf 87046201075363972919787536) (lf 1008923973335646294) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 8855337975369133785142) (lf 1581121) (lf 1581121)) (node (lf 193520556703776) (lf 82472499068936) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309863) (lf 7305631313796454940698) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 7010555471708161441828) (lf 40134926082057)) (node (lf 8633859947400709554314) (lf 963880277192015896) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490495625) (lf 8634040102376557953088) (lf 13490495625) (lf 13490495625)) (node (lf 1062978719843958954) (lf 7231799293808627335180) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 119856096296984) (lf 7674737344151785357360) (lf 11879456905)) (node (lf 106114751783085) (lf 981890277923356712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898670280) (lf 8855446081551400173658) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 974899) (lf 8191029990041315360788) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 1116992772475125814) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622839) (lf 7896107278036934131756) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 101166881873968) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 7453205264187376533526) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1053965467167572064) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 93468823470106) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 90170691190816) (lf 1204357)) (node (lf 1368103) (lf 105557411561496) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 7896107285733515526202) (lf 125907571876035) (lf 125907571876035)) (node (lf 129757741859012) (lf 855785093397463048) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1155085) (lf 3359091) (lf 93469628776486) (lf 1155085)) (node (lf 130303739125925) (lf 1080987063388209176) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529741) (lf 8043744296414825070664) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 117656804573224) (lf 1071965575314260038) (lf 14161240211)) (node (lf 1466515) (lf 1080983764853276712) (lf 1466515) (lf 1466515)) (node (lf 1810643) (lf 9150639028225121796196) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 8191075026037589147668) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 1008911878707740736) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 8855473077860397006892) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8191147084731138834454) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 909828290536620064) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1026915279751708696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8486484160886587736122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 108860778528776) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 3375485) (lf 8191264187117543702566) (lf 1433745)) (node (lf 3154468903) (lf 1008900880973791272) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 9150593976835685220424) (lf 14027448523) (lf 14027448523)) (node (lf 16175194287) (lf 7453250294686092181516) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546408279848181766) (lf 864785695783780396) (lf 114362363281476) (lf 84023517546408279848181766)) (node (lf 30239992635415) (lf 6863008545114027376684) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 675621316220600340) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716307161204) (lf 107762072190996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8191210140627843104918) (lf 1035937874518523976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405487) (lf 7896071254737473241142) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070935) (lf 7305577260705321746440) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 7674755344256643710998) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3473761) (lf 6272640672762163413028) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1008908577555300376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 9150639005135377612858) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 7231790286609372577804) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 9328459800) (lf 8191264189316566958122) (lf 5435957261)) (node (lf 1450033) (lf 864793387331960872) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 9150593984532266614870) (lf 7583965257) (lf 7583965257)) (node (lf 132507057660081) (lf 108861046964236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 8486340038001930223660) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761481) (lf 101165808132128) (lf 1761481) (lf 1761481)) (node (lf 16577716415) (lf 7010456384819777716246) (lf 16577716415) (lf 16577716415))) (node (node (lf 123156108132496) (lf 1117010363385823239) (lf 123156108132496) (lf 123156108132496)) (node (lf 11806208975238779502624) (lf 8486466144289054965814) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321425) (lf 6272586614173472079880) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 6272631660065350516762) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3391851) (lf 96768029491236) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 1035937872303685656) (lf 1417261) (lf 1417261)) (node (lf 7181393995) (lf 8412697187890150195264) (lf 7181393995) (lf 7181393995)) (node (lf 7315742821) (lf 82472767504396) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027202705) (lf 123154631229464) (lf 111062486171696) (lf 14027202705)) (node (lf 132504104607917) (lf 1080969471201902632) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 8855464095949909688410) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 1812111373) (lf 963872583899070522) (lf 1812111373) (lf 1812111373)) (node (lf 1531963) (lf 8486403088396713525292) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 111063023394890) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 6272631657866327261206) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 1035953267949748324) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 9150611981338590085174) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 7453223270889304653832) (lf 15369789603) (lf 15369789603)) (node (lf 3506487) (lf 96767358402586) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 6494019613846566944800) (lf 1335431)) (node (lf 56628540153895) (lf 125351036780568) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907571875973) (lf 8486403096093294919738) (lf 125907571875973) (lf 125907571875973)) (node (lf 129757741613220) (lf 999900281473581064) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 774698310208405636) (lf 3506547) (lf 7453277330577507614758) (lf 774698310208405636)) (node (lf 130304007577741) (lf 1117018059967332376) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495254455284170764) (lf 8634040106774604464200) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 62129856897103) (lf 7453205258689818394636) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1677893637) (lf 125353386082344) (lf 13960151120) (lf 1677893637)) (node (lf 12550824099) (lf 1080987063388209192) (lf 12550824099) (lf 12550824099)) (node (lf 14832787605) (lf 9150666053121420951658) (lf 14832787605) (lf 14832787605)) (node (lf 2040055) (lf 7453232284685629177876) (lf 2040055) (lf 2040055))) (node (node (lf 6375596055) (lf 1053947875249963072) (lf 6375596055) (lf 6375596055)) (node (lf 499771) (lf 9150666019036560490540) (lf 499771) (lf 499771)) (node (lf 53332690001951) (lf 7231754255613330292744) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375385) (lf 909828289865531414) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 7453340377673756033056) (lf 4630814725)) (node (lf 26940786647049) (lf 1116987273641295896) (lf 26940786647049) (lf 26940786647049)) (node (lf 127007083520195) (lf 8412724206189379584058) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 8781559980984648679432) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 3473789) (lf 130853024677926) (lf 1695883)) (node (lf 7449468967) (lf 1080958476085461032) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 7453277316283856453644) (lf 16040911055) (lf 16040911055))) (node (node (lf 963857191810515078) (lf 981879286095626284) (lf 111063962566726) (lf 963857191810515078)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134471) (lf 792716006044074006) (lf 14430134471) (lf 14430134471)) (node (lf 1007723) (lf 7674755343157132083220) (lf 1007723) (lf 1007723))) (node (node (lf 53328528793625) (lf 1080973870792310856) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 8633941017687197483062) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 8781316786604770230280) (lf 14967038111) (lf 14967038111)) (node (lf 3244321) (lf 114359276273686) (lf 3244321) (lf 3244321)))) (node (node (node (lf 581639) (lf 3375461) (lf 7305658340891777351716) (lf 581639)) (node (lf 129204361732267) (lf 1116994970222805016) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477224663142137864) (lf 8265042170506912530496) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 130307900137643) (lf 81373255860236) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 100064886702104) (lf 855785096081817648) (lf 3288604689)) (node (lf 62126769446957) (lf 1008908577555300392) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 9150611998930776129622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124760752) (lf 8781559983183671934988) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6107389979) (lf 1026920779927552054) (lf 6107389979) (lf 6107389979)) (node (lf 135802505322647) (lf 7379562415175108132908) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711868617) (lf 936836691678330912) (lf 16711868617) (lf 16711868617)) (node (lf 16510599358) (lf 6051252714582900473878) (lf 16510599358) (lf 16510599358))) (node (node (lf 123158188531856) (lf 1008926172627337306) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691389089) (lf 8265123229802647207990) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101304993) (lf 84671522357256) (lf 15101304993) (lf 15101304993)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867)))) (node (node (node (lf 900799099506311300) (lf 3539307) (lf 7453340379872779288612) (lf 900799099506311300)) (node (lf 59926672416811) (lf 1008923970718318616) (lf 59926672416811) (lf 59926672416811)) (node (lf 129207314768067) (lf 8634085138372831739968) (lf 129207314768067) (lf 129207314768067)) (node (lf 925805) (lf 6493947545257412608012) (lf 925805) (lf 925805))) (node (node (lf 1812111379) (lf 128651921014808) (lf 891817192172601406) (lf 1812111379)) (node (lf 1080969475564880044) (lf 1008916274136809512) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839151171) (lf 9150666044325327929434) (lf 5839151171) (lf 5839151171)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 4093911061) (lf 1026922978950807610) (lf 4093911061) (lf 4093911061)) (node (lf 34638576115755) (lf 8265105209906579554348) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245066955) (lf 1507445) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 6272640665065582018582) (lf 3227913) (lf 3227913))) (node (node (lf 55528357437477) (lf 1080989264223535204) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 8855491097756464660534) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7231871349203642138632) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 7453340374375221149722) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 7674755346455666966554) (lf 286725)) (node (lf 11611185315) (lf 1080992562489983082) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 8043645209526441345082) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 91268592222216) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 221195) (lf 3342703) (lf 108862657576996) (lf 221195)) (node (lf 90673421238059478307651620) (lf 1026940568519524376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8634058124478159274122) (lf 9150611986836148224064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 7453178237092054122508) (lf 16175177963) (lf 16175177963))) (node (node (lf 10403094675) (lf 136348770959384) (lf 936856486981271620) (lf 10403094675)) (node (lf 1466419) (lf 1117002666804314152) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8855473106447699329120) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 6125039689778361270292) (lf 1728691) (lf 1728691))) (node (node (lf 1279055281267048460) (lf 1116994971498381370) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 94905178115550791936065562) (lf 8412724198492798189612) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 999920078253867162) (lf 13288562758) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 8191102048734865047574) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3424585) (lf 7305703374689027883040) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 819749693805658136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 8265105217603160948794) (lf 56629748359235) (lf 56629748359235)) (node (lf 65428391780391) (lf 7305793433487435923464) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 139275) (lf 3424633) (lf 12349390886) (lf 139275)) (node (lf 1062944631225090188) (lf 1117024657037197336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 8634058121173113978952) (lf 7449747535) (lf 7449747535)) (node (lf 132507192090855) (lf 7453223273088327909388) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 30238247673875) (lf 131950455947304) (lf 108864402407486) (lf 30238247673875)) (node (lf 12416491669) (lf 1117018059967332392) (lf 12416491669) (lf 12416491669)) (node (lf 14832672917) (lf 9127813128) (lf 14832672917) (lf 14832672917)) (node (lf 2023607) (lf 96766955749396) (lf 2023607) (lf 2023607))) (node (node (lf 14966595743) (lf 981894675969933319) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195735) (lf 5534689829625983565832) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522841) (lf 8191210135125922136086) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3162463) (lf 7674737335355692335136) (lf 10000375941)) (node (lf 32438747504683) (lf 1008906378532012056) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 8486529196882861523002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108012517094375590) (lf 130851011411976) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695903) (lf 9060024331) (lf 12349423658) (lf 1695903)) (node (lf 16040468655) (lf 963870381587218472) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 9150639012831959007304) (lf 16040845519) (lf 16040845519)) (node (lf 62129722499121) (lf 936849886958714892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13745439023113) (lf 1080958477897957420) (lf 8191291228506517274698) (lf 13745439023113)) (node (lf 105015777091763) (lf 9150404810258172526636) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430036119) (lf 10067337238) (lf 14430036119) (lf 14430036119)) (node (lf 958573) (lf 122055723565076) (lf 958573) (lf 958573))) (node (node (lf 53328528744465) (lf 1117002668079775816) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292335) (lf 8412616117599299239990) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818464) (lf 7453160220494521352200) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211559) (lf 828750302701420570) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3539301) (lf 7453250307880231714852) (lf 13745036271621)) (node (lf 129205167055019) (lf 1053947873035026456) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490512009) (lf 9150485886046581620800) (lf 13490512009) (lf 13490512009)) (node (lf 1071986469458690250) (lf 6272568601973985820684) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456909) (lf 117656804573208) (lf 104465416306736) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 1116994970222805032) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085524113) (lf 9150666042126304673878) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007735) (lf 7305586274501646270484) (lf 1007735) (lf 1007735))) (node (node (lf 837756402512576650) (lf 1053942377691824182) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9076653869361651826838) (lf 8633941012189639344172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354475983048) (lf 792724802137096230) (lf 136354475983048) (lf 136354475983048)) (node (lf 3227907) (lf 7010483406417541988374) (lf 3227907) (lf 3227907))) (node (node (lf 11476967587) (lf 1117012563684425818) (lf 11476967587) (lf 11476967587)) (node (lf 106115624206496) (lf 8412724203990356328502) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913040483) (lf 7453205256490795139080) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 7010528444612839030810) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 114359544709146) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 94560953106456) (lf 15369347237) (lf 15369347237)) (node (lf 6778560579) (lf 8633941019886220738618) (lf 6778560579) (lf 6778560579)) (node (lf 130307497681061) (lf 828759097586614280) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1269899) (lf 3457393) (lf 122056797306916) (lf 1269899)) (node (lf 97318390292645) (lf 1026943867054456856) (lf 97318390292645) (lf 97318390292645)) (node (lf 5033730061) (lf 8855491103254022799424) (lf 5033730061) (lf 5033730061)) (node (lf 16175177901) (lf 6125039685380314759180) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 102263909990440) (lf 936857586492899398) (lf 12013723795)) (node (lf 1499315) (lf 1117010363385823272) (lf 1499315) (lf 1499315)) (node (lf 14430134419) (lf 8855473108646722584676) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7010483405318030360596) (lf 2023543) (lf 2023543))) (node (node (lf 2214846487) (lf 900825487919087680) (lf 2214846487) (lf 2214846487)) (node (lf 102816351084699) (lf 8634103141776224976940) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1071971068376105040) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 828759098526138390) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3457357) (lf 8781442900588476366880) (lf 872488965)) (node (lf 1035923583015338118) (lf 963864884028997656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151012419) (lf 9150548933142830039098) (lf 56630151012419) (lf 56630151012419)) (node (lf 13208400242012121219110) (lf 107761266884616) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187979) (lf 3539321) (lf 7453376409769309945894) (lf 1187979)) (node (lf 3288719399) (lf 900814488306286632) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8486511190180933402696) (lf 6375989319) (lf 6375989319)) (node (lf 16175194343) (lf 91268860657676) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447049751) (lf 819749699509993516) (lf 8781560010671462629438) (lf 47832447049751)) (node (lf 12349374612) (lf 1080992560946429992) (lf 12349374612) (lf 12349374612)) (node (lf 52232641372183) (lf 747674512212148236) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 7453340371076686266388) (lf 2039929) (lf 2039929))) (node (node (lf 12819095703) (lf 1008916276754251848) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935505438) (lf 8855274924974350483510) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321431) (lf 6272559592575707807752) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 7453376400973216923670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 111061412429856) (lf 13221666949)) (node (lf 58827831877675) (lf 900822184887795736) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 8855473085556978401338) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 119856096296967) (lf 7453376411968333201450) (lf 1140957193)) (node (lf 12819226791) (lf 1053942375476805672) (lf 12819226791) (lf 12819226791)) (node (lf 62127843434569) (lf 9150566962934502342742) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107217) (lf 7674728317161321299980) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261021641035644936) (lf 900819990092513334) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091735) (lf 8043618180232095678508) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 747685507328426016) (lf 122609976533143) (lf 122609976533143)) (node (lf 1933532) (lf 6272586621870053474326) (lf 1933532) (lf 1933532))) (node (node (lf 123708011454623) (lf 1008923973604081750) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356162593) (lf 9150485880549023481910) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 5903651732698609958920) (lf 15101321437) (lf 15101321437)) (node (lf 3408169) (lf 7453205266386399789082) (lf 3408169) (lf 3408169)))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 7231916400593078714404) (lf 79790579942186610048679940)) (node (lf 8633913991695816810634) (lf 981894675969933336) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027399305) (lf 8855401031261475225664) (lf 14027399305) (lf 14027399305)) (node (lf 1071985919098699946) (lf 7305586270103599759372) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 123151744958471) (lf 108863462883376) (lf 14026940553)) (node (lf 132503030849709) (lf 1008911876090232872) (lf 132503030849709) (lf 132503030849709)) (node (lf 1008921229322158224) (lf 9150593986731289870426) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007715) (lf 82473304375316) (lf 1007715) (lf 1007715))) (node (node (lf 2214813717) (lf 900822184887795719) (lf 2214813717) (lf 2214813717)) (node (lf 136902151184567) (lf 8043681230626878980140) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002698) (lf 855780694075883568) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3449251) (lf 8191075027137100775446) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 1053965467436007520) (lf 12013854883) (lf 12013854883)) (node (lf 5570601027) (lf 8486529194683838267446) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 6272631650169745866760) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7305703371390492999706) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 828753601639006240) (lf 1335429)) (node (lf 30239321546787) (lf 109955994943512) (lf 30239321546787) (lf 30239321546787)) (node (lf 15369543875) (lf 8043681238323460374586) (lf 15369543875) (lf 15369543875)) (node (lf 129757741858980) (lf 891813890416492552) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 3020038157) (lf 3391859) (lf 828759099599880230) (lf 3020038157)) (node (lf 130303739125901) (lf 1117015860944044056) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495254455284219972) (lf 8265105225299742343240) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 62129856929895) (lf 7010483400919983849484) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7748434236364146507923) (lf 119856096297000) (lf 936859785516154954) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1117012562409111592) (lf 12550856883) (lf 12550856883)) (node (lf 1728709) (lf 9150666049822886068324) (lf 1728709) (lf 1728709)) (node (lf 7986798679) (lf 87970862596116) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112411) (lf 1026926277217255488) (lf 4228112411) (lf 4228112411)) (node (lf 102816283967642) (lf 9150620983040286703660) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 96767089967126) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 936849888300892192) (lf 2483134469)) (node (lf 26940786663461) (lf 1035922479140667416) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768226848774) (lf 8634058113476532584506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 7674755336560062316552) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 3391869) (lf 111061815083046) (lf 1695889)) (node (lf 4228243499) (lf 1026915279751708712) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 8486529204579442917448) (lf 14027448519) (lf 14027448519)) (node (lf 16040943847) (lf 93467883945996) (lf 16040943847) (lf 16040943847))) (node (node (lf 84023517546408279781031942) (lf 900814492534374444) (lf 122058944790596) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 7084369473998944649260) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 693635714730115092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 25233924212) (lf 7453376399873705295892) (lf 25233924212) (lf 25233924212))) (node (node (lf 1318945) (lf 1053952273028038728) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 8043645207327418089526) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 7453151213295266594824) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 8191264178321450680342) (lf 3490077) (lf 3490077)))) (node (node (node (lf 73735) (lf 3490145) (lf 6494001601647080685604) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1026922976333217816) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 9150666026733141884986) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 7305577262904345001996) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731785) (lf 94567060045848) (lf 111062083518506) (lf 2214731785)) (node (lf 62125695688745) (lf 900822184887795752) (lf 62125695688745) (lf 62125695688745)) (node (lf 7584096337) (lf 8486529212276024311894) (lf 7584096337) (lf 7584096337)) (node (lf 132507124990160) (lf 7674755338759085572108) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3959676955) (lf 981884783653765174) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 8633913990591875072044) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040023) (lf 101165808181280) (lf 2040023) (lf 2040023)) (node (lf 16040845503) (lf 7453178242589612261398) (lf 16040845503) (lf 16040845503))) (node (node (lf 123158188531870) (lf 1117010364392734806) (lf 123158188531870) (lf 123158188531870)) (node (lf 1441187619047604256) (lf 8634040096878999814198) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321377) (lf 7010456377123196321800) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 6493992588950267789338) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869320014209030) (lf 3441003) (lf 8781442902787499622436) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 1053952271081603096) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 9150566950839874437184) (lf 120410416439491) (lf 120410416439491)) (node (lf 893035) (lf 6051225687487578062860) (lf 893035) (lf 893035))) (node (node (lf 7674638256168252833928) (lf 125353386082328) (lf 8191291214212866113584) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 1116998268757737512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898621072) (lf 9150612001129799385178) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 811059) (lf 6272586620770541846548) (lf 811059) (lf 811059))) (node (node (lf 4093861909) (lf 981886982677020730) (lf 4093861909) (lf 4093861909)) (node (lf 34638710399003) (lf 8633977040986658373676) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350219) (lf 111063023444042) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 6493992586751244533782) (lf 3383707) (lf 3383707))) (node (node (lf 8338730055520019054755) (lf 1053967666190827620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8634112154473037873206) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 7674584199774221926408) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 909828290133966874) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 828755800662294560) (lf 1597575)) (node (lf 56628540203047) (lf 126450682626072) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 8633977048683239768122) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 12349145096) (lf 1892455) (lf 1892455))) (node (node (lf 79174300680324) (lf 3539315) (lf 7674638259462424887334) (lf 79174300680324)) (node (lf 130303739076749) (lf 1053968763756265496) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 9150548940839411433544) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 87970325725196) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1243006692703223812) (lf 125353654517800) (lf 14899675230) (lf 1243006692703223812)) (node (lf 12550824083) (lf 1117015860944044072) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 666607519896076296) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 91269397528596) (lf 16712130791) (lf 16712130791))) (node (node (lf 6375858207) (lf 1080969472745799744) (lf 6375858207) (lf 6375858207)) (node (lf 4362575917) (lf 7084387493895012302902) (lf 4362575917) (lf 4362575917)) (node (lf 52232909938767) (lf 7305541231908302716936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408153) (lf 936849887629803542) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 104464342564896) (lf 9463472261)) (node (lf 1333091880732508196) (lf 837769590141796376) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 127007486189767) (lf 8486511182484352008250) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 8191291192222633558024) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 3506557) (lf 828759099868315690) (lf 1302663)) (node (lf 7449600047) (lf 1116987273641295912) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 8634112164368642523208) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 7674638245168773726220) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 1008900883591462956) (lf 8191291226307494019142) (lf 963870385950048390)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134423) (lf 101165137043478) (lf 14430134423) (lf 14430134423)) (node (lf 1007707) (lf 8191264177221939052564) (lf 1007707) (lf 1007707))) (node (node (lf 2214797329) (lf 1080973871060746312) (lf 2214797329) (lf 2214797329)) (node (lf 12953575583) (lf 9150449851752004452406) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 5682272789415183171592) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3277089) (lf 6051252716781923729434) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122439) (lf 3391845) (lf 7453232293481722200100) (lf 1122439)) (node (lf 102815948431523) (lf 900825483422728216) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614661) (lf 8412616123096857378880) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 5682272791614206427148) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 102263641554968) (lf 891813893100847152) (lf 5436088337)) (node (lf 35737416572945) (lf 1026922976333217832) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573321) (lf 8855473100950141190230) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506990543024) (lf 114358605185036) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 32437673615379) (lf 1035927979182309430) (lf 32437673615379) (lf 32437673615379)) (node (lf 7010591510958326464662) (lf 7896071249239915102252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 10738376736) (lf 1843401) (lf 1843401)) (node (lf 15973728446) (lf 6125039690877872898070) (lf 15973728446) (lf 15973728446))) (node (node (lf 2617548835) (lf 1026940571136852058) (lf 2617548835) (lf 2617548835)) (node (lf 106115691323553) (lf 8412697182392592056374) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 6272613635771236352008) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375405) (lf 7231871359099246788634) (lf 3375405) (lf 3375405)))) (node (node (node (lf 109960357789828) (lf 3162479) (lf 7453367401470543560740) (lf 109960357789828)) (node (lf 33538124898341) (lf 1026938369496236056) (lf 33538124898341) (lf 33538124898341)) (node (lf 981897982089117834) (lf 9150593972437638709312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194605) (lf 828747003226963980) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812127763) (lf 128652189450264) (lf 909831590682116158) (lf 1812127763)) (node (lf 1080961229026328720) (lf 1026930672914726952) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839151123) (lf 8486529217773582450784) (lf 5839151123) (lf 5839151123)) (node (lf 2023635) (lf 7453178241490100633620) (lf 2023635) (lf 2023635))) (node (node (lf 4093911053) (lf 1053944576715079738) (lf 4093911053) (lf 4093911053)) (node (lf 34638576050203) (lf 8855401020266358947884) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 1507451) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681))) (node (node (lf 55528088969221) (lf 1117018061242564708) (lf 55528088969221) (lf 55528088969221)) (node (lf 13624729795) (lf 9150639002936354357302) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7305658325498614562824) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 8191210137324945391642) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 8191264180520473935898) (lf 548869)) (node (lf 125905692565667) (lf 1080992562758418538) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 8265006138411358617658) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 6494019600652427411464) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 352267) (lf 3375473) (lf 7674755351953225105444) (lf 352267)) (node (lf 90673421238059478307651596) (lf 1053962166686400536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436432453) (lf 8634112159970596012096) (lf 5436432453) (lf 5436432453)) (node (lf 15906726117) (lf 7674539165976971395084) (lf 15906726117) (lf 15906726117))) (node (node (lf 12013707411) (lf 94567328481320) (lf 13154844740) (lf 12013707411)) (node (lf 3959873587) (lf 1008923970718318632) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 9150621011627589025888) (lf 1728659) (lf 1728659)) (node (lf 135255098540210) (lf 6272613642368306118676) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1279055281669701644) (lf 900825483422728199) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 105015911276715) (lf 8486511174787770613804) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 936859781019861066) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 91269531746326) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3457353) (lf 7453277327278972731424) (lf 1597587)) (node (lf 127005875298467) (lf 837764092583575576) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 8412679170193105797178) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7453367386077380771848) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 3449251) (lf 7453340380972290916390) (lf 253969)) (node (lf 1062946280693858444) (lf 819749693805658152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 8855419050058031251528) (lf 5302214727) (lf 5302214727)) (node (lf 16175194347) (lf 90169349013516) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650343447) (lf 131950724382760) (lf 7674755366246876266558) (lf 30238650343447)) (node (lf 12349489316) (lf 1053968763756265512) (lf 12349489316) (lf 12349489316)) (node (lf 120960373522580) (lf 675616917771436044) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577781975) (lf 909828289731313684) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579287) (lf 981894678989979720) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 8412553067204515938358) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 5682263782215928414216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 108862389141536) (lf 11074117765)) (node (lf 58827026571307) (lf 1053942375476805656) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466154191170060422) (lf 8634103149472806371386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 5534689831825006821388) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695919) (lf 100064618266635) (lf 7453340383171314171946) (lf 1695919)) (node (lf 11745452199) (lf 981884780365135912) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 9150666034429723279432) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 12349177868) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 18143619768329) (lf 1116987274916986924) (lf 114362765934666) (lf 18143619768329)) (node (lf 101717107957927) (lf 7084387488397454164012) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577650839) (lf 909811794976522266) (lf 16577650839) (lf 16577650839)) (node (lf 892989) (lf 5903651740395191353366) (lf 892989) (lf 892989))) (node (node (lf 53330676293657) (lf 981902375571374166) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 8486403093894271664182) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457250336) (lf 7674521149379438624776) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 7010483408616565243930) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40134925950981) (lf 3359079) (lf 93469494558756) (lf 40134925950981)) (node (lf 129205167022243) (lf 1080969471201902616) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027399365) (lf 8265105220901695832128) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458690218) (lf 6493929530858903093260) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14026940557) (lf 117657073008664) (lf 107763951239216) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 900825483422728232) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 132505178546321) (lf 8412724223781565628506) (lf 132505178546321) (lf 132505178546321)) (node (lf 974947) (lf 7453160227091591118868) (lf 974947) (lf 974947))) (node (node (lf 981871590588432522) (lf 1080963975456096310) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 909818392046288934) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 7231844335302459260950) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 1026943869403299936) (lf 12013838499) (lf 12013838499)) (node (lf 106115221553312) (lf 8634085132875273601078) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 7674566185375712411656) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 6272631663363885400096) (lf 1106053)) (node (lf 15369281669) (lf 100059182333976) (lf 15369281669) (lf 15369281669)) (node (lf 6778593349) (lf 8855301948771138011194) (lf 6778593349) (lf 6778593349)) (node (lf 125909316706469) (lf 7453277314084833198088) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1400971) (lf 3482023) (lf 130852890460196) (lf 1400971)) (node (lf 130304007577771) (lf 1035951066443415576) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315529797) (lf 9150639008433912496192) (lf 7315529797) (lf 7315529797)) (node (lf 15906676909) (lf 6272613637970259607564) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 105562176487464) (lf 999907981276201030) (lf 14161207443)) (node (lf 1532083) (lf 1008926169741606952) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 9150621013826612281444) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7305631310497920057364) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 963875882433953856) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454634) (lf 8855464070661142249516) (lf 104466155454634) (lf 104466155454634)) (node (lf 1810651) (lf 14899175518) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 7453277321781414592534) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 855785095008075808) (lf 1409359877)) (node (lf 1035927981061849222) (lf 981879282806915096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687883331) (lf 8265123232001670463546) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208400238163494748198) (lf 7453376393276635529224) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187975) (lf 3187075) (lf 108862791794726) (lf 1187975)) (node (lf 4228259887) (lf 963864884028997672) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 8634085142770878251080) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 6494019602851450667020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84022336846697872777953286) (lf 837764098019508268) (lf 114361960628286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 1117021358502264872) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 9396199436) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161204) (lf 7453367392674450538516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14966579351) (lf 1026930675263766600) (lf 14966579351) (lf 14966579351)) (node (lf 11732417495893667069982) (lf 9150422830154240180278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321423) (lf 6493920521460625080328) (lf 15101321423) (lf 15101321423)) (node (lf 3391773) (lf 7674737329858134196246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 8781559994178788212768) (lf 13221798021)) (node (lf 58827831894059) (lf 963872580610506776) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120453701) (lf 9150620990736868098106) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609034) (lf 828743704692031500) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 123154362793995) (lf 108863060230186) (lf 2214731789)) (node (lf 16040452263) (lf 1080963973643681832) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 8412724221582542372950) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107185) (lf 107761535320076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261025489527685128) (lf 963870384875814966) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107859607) (lf 8264979109117012951084) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 792721503199559712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577847519) (lf 6493947550754970746902) (lf 16577847519) (lf 16577847519))) (node (node (lf 123708011454609) (lf 1080981567373705302) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187619047702576) (lf 8265105215404137693238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025212113) (lf 6051225685288554807304) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 87971265249306) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760533807327459983364) (lf 3539303) (lf 7305703376888051138596) (lf 79791760533807327459983364)) (node (lf 8633913990596238000266) (lf 1008916274136809496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936859236700815496) (lf 9150548936441364922432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 7453160222693544607756) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 123154362794008) (lf 7674755358550294872112) (lf 11879587985)) (node (lf 132504104607919) (lf 1026926274868150312) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360086160) (lf 8486529214475047567450) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1007699) (lf 5903651739295679725588) (lf 1007699) (lf 1007699))) (node (node (lf 2214813709) (lf 900822184887795723) (lf 2214813709) (lf 2214813709)) (node (lf 16711688377) (lf 8265042159511796252716) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844703002650) (lf 936845487368699952) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3482023) (lf 87970996813846) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 1080987064931844192) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8634103147273783115830) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 828752500516749320) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 7453277323980437848090) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 7453232291282698944544) (lf 1597573)) (node (lf 30239724216359) (lf 117653515862040) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 8265042167208377647162) (lf 15369576645) (lf 15369576645)) (node (lf 125909249589412) (lf 909828288926007304) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 3020005381) (lf 3424627) (lf 7231916401692590342182) (lf 3020005381)) (node (lf 97318390243469) (lf 1053967664244621336) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254455284219916) (lf 8412679177889687191624) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 62129856929871) (lf 7231844329804901122060) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220629) (lf 123154362794024) (lf 999910180299456586) (lf 1220629)) (node (lf 12282388643) (lf 1026943867054456872) (lf 12282388643) (lf 12282388643)) (node (lf 1728661) (lf 9150639029324633423974) (lf 1728661) (lf 1728661)) (node (lf 7986798647) (lf 7453223277486374420500) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 1035933476472012864) (lf 6375596059) (lf 6375596059)) (node (lf 4362575931) (lf 8855491092258906521644) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034719) (lf 5903588682303826657288) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 855785094336987158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 999900283084193824) (lf 2483200005)) (node (lf 22542605918217) (lf 1053936877918584856) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768159698950) (lf 8855419042361449857082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 8191264170624869285896) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 3416479) (lf 114360350015526) (lf 1302667)) (node (lf 7449468971) (lf 1035922479140667432) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 8634103157169387765832) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 828759097855049740) (lf 16040943823) (lf 16040943823))) (node (node (lf 118209782145171) (lf 900814492802809900) (lf 7674755370644922777670) (lf 118209782145171)) (node (lf 65424633159703) (lf 7379517379178834346028) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248573974) (lf 720658411603361814) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 7674737328758622568468) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214846489) (lf 1053952271081603083) (lf 2214846489) (lf 2214846489)) (node (lf 12953575611) (lf 8412580088802280210486) (lf 12953575611) (lf 12953575611)) (node (lf 14967070879) (lf 8191020976244990836744) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 111060741341206) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3514795) (lf 828753601907441700) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1035930175722176536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477224663142154308) (lf 7896107289032050409536) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407546245323) (lf 7453151215494289850380) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 94560952975371) (lf 8781559999676346351658) (lf 3288473609)) (node (lf 35737416605737) (lf 963872580610506792) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 8634103164865969160278) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124990128) (lf 8191264172823892541452) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3959644179) (lf 1008906381149601846) (lf 3959644179) (lf 3959644179)) (node (lf 105015642841239) (lf 8855274919476792344620) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101255881) (lf 909815093511405600) (lf 15101255881) (lf 15101255881)) (node (lf 16510730462) (lf 8191048005539336503318) (lf 16510730462) (lf 16510730462))) (node (node (lf 1008911880453079184) (lf 1117010364661170262) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187618913386528) (lf 8855401025763917086774) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025113761) (lf 7453178234893030866952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 7010501423015074758682) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3457387) (lf 909828290805055524) (lf 79174032212100)) (node (lf 33538393350187) (lf 1080973869248479256) (lf 33538393350187) (lf 33538393350187)) (node (lf 129206509461699) (lf 8412724209487914467392) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315742765) (lf 6125012663782550487052) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 125353654517784) (lf 114361021104176) (lf 1204243)) (node (lf 132504104607889) (lf 963880277192015912) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 828747003763834900) (lf 679987) (lf 679987))) (node (node (lf 4093861901) (lf 1008908580172857402) (lf 4093861901) (lf 4093861901)) (node (lf 33539064487963) (lf 8855337969871575646252) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610379350171) (lf 114361558278224) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 7453223278585886048278) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 1053967666459263076) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8855473083357955145782) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 90169080578056) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 936849887898239002) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 7453250305681208459296) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 128649974317080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 8855337977568157040698) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808365639) (lf 1071957875511640072) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 774698310208405636) (lf 3252619) (lf 96768163708966) (lf 774698310208405636)) (node (lf 792728653582860428) (lf 1117019159478976536) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 8265123239698251857992) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143666798638) (lf 6272631652368769122316) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1220755) (lf 126452897726504) (lf 15973417070) (lf 1220755)) (node (lf 12416606373) (lf 1035953265466703912) (lf 12416606373) (lf 12416606373)) (node (lf 1810629) (lf 909801899371872264) (lf 1810629) (lf 1810629)) (node (lf 16712130743) (lf 6494019607249497178132) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829787) (lf 1116998269764829248) (lf 10805829787) (lf 10805829787)) (node (lf 532541) (lf 7379535399074901999670) (lf 532541) (lf 532541)) (node (lf 105784551419033653416149022) (lf 7453115184498247565320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424537) (lf 999900282413105174) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 7453367399271520305184) (lf 10000343173)) (node (lf 1333091880732508168) (lf 864791188308672536) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 127008023060679) (lf 8634085135074296856634) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 114358336749576) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433735) (lf 3539325) (lf 7453277332776530870314) (lf 1433735)) (node (lf 11879702699) (lf 837769590141796392) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8855473093253559795784) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 96766418878476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 963870386419851398) (lf 1008900883859898412) (lf 114362497499206) (lf 963870386419851398)) (node (lf 11437512780695877238806) (lf 8412535047308448284716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967038151) (lf 101165137092630) (lf 14967038151) (lf 14967038151)) (node (lf 1007675) (lf 111060607123476) (lf 1007675) (lf 1007675))) (node (node (lf 4362346521) (lf 1117002666804314119) (lf 4362346521) (lf 4362346521)) (node (lf 12819325111) (lf 7896107283534492270646) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 6125039693076896153626) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7674593222366639472676) (lf 1237127)) (node (lf 129204227498147) (lf 981890277923356696) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512069) (lf 8486403099391829803072) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 5903633720499123699724) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 102263909990424) (lf 909828291610361904) (lf 5436219409)) (node (lf 62126769446953) (lf 1035930175722176552) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 9150621006130030886998) (lf 132505178595529) (lf 132505178595529)) (node (lf 974965) (lf 5682272796012252938260) (lf 974965) (lf 974965))) (node (node (lf 85232590957989897410068490) (lf 1053942375476805639) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2040033) (lf 10738425888) (lf 2040033) (lf 2040033)) (node (lf 135255903944894) (lf 6272613643467817746454) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 2885984291) (lf 1053962168901124186) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 8634058111277509328950) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101206689) (lf 828750301493461000) (lf 15101206689) (lf 15101206689)) (node (lf 3391789) (lf 7453232287984164061210) (lf 3391789) (lf 3391789)))) (node (node (node (lf 109960827576454) (lf 3244399) (lf 107763145932836) (lf 109960827576454)) (node (lf 24741897609229) (lf 1080981565829988376) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053955576127045770) (lf 8486529200181396406336) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 893029) (lf 7010456379322219577356) (lf 893029) (lf 893029))) (node (node (lf 3422740499) (lf 131950455947288) (lf 12752191550) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 1035937872303685672) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107586579) (lf 8634103170363527299168) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 7674539170375017906196) (lf 2023603) (lf 2023603))) (node (node (lf 4093812749) (lf 1080966174479351866) (lf 4093812749) (lf 4093812749)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245001371) (lf 909831586185822270) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 55528357404677) (lf 1053968765970890854) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 8634112179769926238370) (lf 7453232278088559411208) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 107762474844186) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286739) (lf 3309887) (lf 111061009776666) (lf 286739)) (node (lf 15369281699) (lf 1117021359777448042) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 8412580091001303466042) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 7453250292487068925960) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 614411) (lf 3408241) (lf 111061680865316) (lf 614411)) (node (lf 90673421238057828838834188) (lf 1080983764853276696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7315529803) (lf 8855473088855513284672) (lf 7315529803) (lf 7315529803)) (node (lf 15906726061) (lf 84671790792716) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 100064618266664) (lf 1071964475802632260) (lf 14161191059)) (node (lf 3691405347) (lf 1026938369496236072) (lf 3691405347) (lf 3691405347)) (node (lf 14698602707) (lf 9150639026026098540640) (lf 14698602707) (lf 14698602707)) (node (lf 991349) (lf 6493974571253223391252) (lf 991349) (lf 991349))) (node (node (lf 1302559) (lf 900825487650652224) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 8855446056262632734764) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 936859781422514250) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 6494019608349008805910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3490121) (lf 8191147090228696973344) (lf 1597603)) (node (lf 127005875364007) (lf 864785690750451736) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687899719) (lf 8634040099078023069754) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 7674728314962298044424) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385041) (lf 3473785) (lf 104464745218086) (lf 385041)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 9150566955237920948296) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090831) (lf 6272640659568023879692) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47830836387863) (lf 136348502523944) (lf 8191264200311683235902) (lf 47830836387863)) (node (lf 12349489300) (lf 1080990361923141672) (lf 12349489300) (lf 12349489300)) (node (lf 1761367) (lf 720652914045222924) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 936849887495585812) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095707) (lf 981894675969933323) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 8486340043499488362550) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321435) (lf 5903624711100845686792) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 7674728322658879438870) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7674755349754201849888) (lf 13221601413)) (node (lf 32438613270563) (lf 1116992771199516696) (lf 32438613270563) (lf 32438613270563)) (node (lf 8486466157489772093574) (lf 8855464078357723643962) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 109960223064075) (lf 8781505956480817807402) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1008906378532012072) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 8265123247394833252438) (lf 5436465225) (lf 5436465225)) (node (lf 1657386792662171696) (lf 7453340366678639755276) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143619751945) (lf 837769595577647158) (lf 122059750096976) (lf 18143619751945)) (node (lf 101717107957911) (lf 7379535393577343860780) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 909811795379175450) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711434936395595836) (lf 6051225692985136201750) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 53330676293649) (lf 981902375839809622) (lf 53330676293649) (lf 53330676293649)) (node (lf 7084410014100092207262) (lf 8633977046484216512566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 8191029983444245594120) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 7231844337501482516506) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666230281) (lf 3408231) (lf 828759099465662500) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 1116998268757737496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 8412679173491640680512) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 828744804203675660) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715081) (lf 119855827861528) (lf 7453376415266868084784) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 963875879145439272) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132506252353681) (lf 8486511200076538052698) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 7674521155976508391444) (lf 974931) (lf 974931))) (node (node (lf 981886983952621706) (lf 1116992772206690358) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 11141079078) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 1035951068658057312) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 6778806339) (lf 8191075019440519381000) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 7674611231267590848538) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 7453223284083444187168) (lf 1138821)) (node (lf 1026915284114751620) (lf 102258474024984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495683) (lf 9150449853951027707962) (lf 13490495683) (lf 13490495683)) (node (lf 130307497435301) (lf 96766150443016) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1663115) (lf 3506545) (lf 7453250308979743342630) (lf 1663115)) (node (lf 95119232770189) (lf 1053965465221333016) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436383245) (lf 9150666030031676768320) (lf 5436383245) (lf 5436383245)) (node (lf 1080994218402152620) (lf 6493974566855176880140) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013756563) (lf 109960223064104) (lf 13289062470) (lf 12013756563)) (node (lf 1466531) (lf 1026940568519524392) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 8855491123045232099428) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 7453205263087864905748) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 981890280943468608) (lf 6375612447) (lf 6375612447)) (node (lf 104466155454618) (lf 9150611975841031946284) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843421) (lf 15972917358) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 7674638250666331865110) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 891813892027105312) (lf 2483101701)) (node (lf 1035927981531652230) (lf 1008900880973791256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98530627489893313900199942) (lf 8412697184591615311930) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 7674737322161552801800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 3219847) (lf 7674755353052736733222) (lf 1302673)) (node (lf 7449485359) (lf 981879282806915112) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 8855446071655795523656) (lf 7449862223) (lf 7449862223)) (node (lf 16175194319) (lf 828755799320117260) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517438318590189256710) (lf 864785695515344940) (lf 108864805060676) (lf 84023517438318590189256710)) (node (lf 34638307680279) (lf 1117024657037197352) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672326) (lf 9396248588) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716307161204) (lf 7674728321559367811092) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14966841503) (lf 1026930675532202056) (lf 14966841503) (lf 14966841503)) (node (lf 11732412989545260630046) (lf 7379562420672666271798) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321375) (lf 828743704423596040) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 108861718052886) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 114359947362336) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 981886979388424216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 40136939708425) (lf 8855491099955487916090) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609002) (lf 7010429357724455305228) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 9060024344) (lf 7674755355251759988778) (lf 3288473613)) (node (lf 16040583343) (lf 1116992771199516712) (lf 16040583343) (lf 16040583343)) (node (lf 6510223433) (lf 8486511197877514797142) (lf 6510223433) (lf 6510223433)) (node (lf 132507191877809) (lf 7453376395475658784780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1261025489527668744) (lf 963870385144250422) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135802102669479) (lf 8412553061706957799468) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 792721503602212896) (lf 1843415) (lf 1843415)) (node (lf 16577847487) (lf 828747003898052630) (lf 16577847487) (lf 16577847487))) (node (node (lf 105563922088080) (lf 1080981567642140758) (lf 105563922088080) (lf 105563922088080)) (node (lf 1441187619047702560) (lf 8412679167994082541622) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123710025212065) (lf 6125012661583527231496) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 6125057707475405668378) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79791760605864921497911300) (lf 3359083) (lf 7453277329477995986980) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 1026930672914726936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 7674521151578461880332) (lf 7584194667) (lf 7584194667))) (node (node (lf 14027071633) (lf 123151744958475) (lf 8191264192615101841456) (lf 14027071633)) (node (lf 106114751766673) (lf 1053947873035026472) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 8634103167064992415834) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007667) (lf 6051225691885624573972) (lf 1007667) (lf 1007667))) (node (node (lf 4093911067) (lf 900822189384204346) (lf 4093911067) (lf 4093911067)) (node (lf 136352328261814) (lf 8412616112101741101100) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 11812167728) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 5570617411) (lf 8855464076158700388406) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 7231862342004387381256) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 8191147086930162090010) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 91270202834976) (lf 1204359)) (node (lf 56628003282983) (lf 123151745089560) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495621) (lf 8412616119798322495546) (lf 13490495621) (lf 13490495621)) (node (lf 1062975421309026468) (lf 936849886690279432) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 368653) (lf 3473779) (lf 7305703377987562766374) (lf 368653)) (node (lf 130304007577765) (lf 1080989262411497496) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495254454881517580) (lf 8486466154184659615816) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 62129856929839) (lf 7305631306099873546252) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1677893651) (lf 123154631229480) (lf 13557497930) (lf 1677893651)) (node (lf 12282388627) (lf 1035951066443415592) (lf 12282388627) (lf 12282388627)) (node (lf 14832787653) (lf 9150666050922397696102) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 90169885884436) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112407) (lf 1053947874981527616) (lf 4228112407) (lf 4228112407)) (node (lf 4094124077) (lf 9150638997438796218412) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 6272523563778688778248) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 891813891356016662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 12349341728) (lf 4630683653)) (node (lf 26940786663433) (lf 1080958476085461016) (lf 26940786663433) (lf 26940786663433)) (node (lf 113812943986883) (lf 9150566947541339553850) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941351) (lf 111059801817096) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 3441021) (lf 122056931524646) (lf 1433739)) (node (lf 4228243495) (lf 1053936877918584872) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8855464086054305038408) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 7010555458514021908492) (lf 16040943791) (lf 16040943791))) (node (node (lf 819742003734659206) (lf 963864887586111532) (lf 8191264204709729747014) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 7896026213243641315372) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038163) (lf 720658412006014998) (lf 14967038163) (lf 14967038163)) (node (lf 16712122552) (lf 108861583835156) (lf 16712122552) (lf 16712122552))) (node (node (lf 6509830175) (lf 1053952273296474184) (lf 6509830175) (lf 6509830175)) (node (lf 12953575607) (lf 8486367065097252634678) (lf 12953575607) (lf 12953575607)) (node (lf 14967038159) (lf 81372987424776) (lf 14967038159) (lf 14967038159)) (node (lf 3178785) (lf 8781559988681230073878) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3539297) (lf 7231871364596804927524) (lf 319495)) (node (lf 102816082665643) (lf 1053944574500093976) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477224663142154248) (lf 8043681241621995257920) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245291) (lf 7674512144379207122956) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 94567328481304) (lf 114360618450986) (lf 5435957257)) (node (lf 62125695672361) (lf 981886979388424232) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192721) (lf 8855464093750886432854) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919390896) (lf 111060070252556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6107127827) (lf 1008906381418037302) (lf 6107127827) (lf 6107127827)) (node (lf 105015642742935) (lf 9150422824656682041388) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950551) (lf 909815093914058784) (lf 16711950551) (lf 16711950551)) (node (lf 16510730430) (lf 84672461881366) (lf 16510730430) (lf 16510730430))) (node (node (lf 1008911880453079184) (lf 1008926172358901850) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389105) (lf 9150548930943806783542) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 7674539163777948139528) (lf 15101305041) (lf 15101305041)) (node (lf 3260715) (lf 7453223280784909303834) (lf 3260715) (lf 3260715)))) (node (node (node (lf 900799099506311300) (lf 3506539) (lf 12349374500) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1117002666804314136) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 8486511185782886891584) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 6272586616372495335436) (lf 7584194661) (lf 7584194661))) (node (node (lf 1543675923) (lf 126452897726488) (lf 130853695766576) (lf 1543675923)) (node (lf 864788446912544912) (lf 981894675969933352) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 9150639022727563657306) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 7010456383720266088468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214764557) (lf 1008908580441292858) (lf 2214764557) (lf 2214764557)) (node (lf 33539064422427) (lf 9150485875051465343020) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733373595) (lf 114361558327376) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 90170020102166) (lf 3211529) (lf 3211529))) (node (node (lf 55528088969251) (lf 1080989263955099748) (lf 55528088969251) (lf 55528088969251)) (node (lf 14161584323) (lf 9150620988537844842550) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 828753600028393480) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 999900282681540634) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 93469226123296) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 131948911853592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9150485882748046737466) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 7453340364479616499720) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 94567664820362) (lf 3375481) (lf 891813892429758502) (lf 94567664820362)) (node (lf 1062946280693907620) (lf 1080992560946429976) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 8412697192288196706376) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143398363182) (lf 6493992581253686394892) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220741) (lf 126453166161960) (lf 7453367415764194721854) (lf 1220741)) (node (lf 12416606357) (lf 1053967664244621352) (lf 12416606357) (lf 12416606357)) (node (lf 1810581) (lf 909801899774525448) (lf 1810581) (lf 1810581)) (node (lf 2023655) (lf 7453250299084138692628) (lf 2023655) (lf 2023655))) (node (node (lf 10805829783) (lf 1116998270033264704) (lf 10805829783) (lf 10805829783)) (node (lf 499757) (lf 7896044233139708969014) (lf 499757) (lf 499757)) (node (lf 12913153249393756454942) (lf 7674476113383164837896) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473689) (lf 12349259798) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 107762877497376) (lf 11074084997)) (node (lf 1333091880732491784) (lf 900819985864507416) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 127008023044291) (lf 8855446063959214129210) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 8781587002582412951560) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695879) (lf 3383707) (lf 96768432144426) (lf 1695879)) (node (lf 11879702695) (lf 864791188308672552) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 9150620998433449492552) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 882806691430170636) (lf 1974385) (lf 1974385))) (node (node (lf 7896026205551422750854) (lf 1026915282369413164) (lf 122059079008326) (lf 7896026205551422750854)) (node (lf 11437512784544503480342) (lf 8633895976193365557292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967038103) (lf 936831193717538838) (lf 14967038103) (lf 14967038103)) (node (lf 1007725) (lf 8781559987581718446100) (lf 1007725) (lf 1007725))) (node (node (lf 6509830169) (lf 1117002667811340360) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 8043681236124437119030) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 828744803935240200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 6272613645666841002010) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3457381) (lf 91270471270436) (lf 1368199)) (node (lf 129205167038635) (lf 1008911876090232856) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399367) (lf 8633977051981774651456) (lf 14027399367) (lf 14027399367)) (node (lf 131407411765419) (lf 6051207673089068548108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 105562176487448) (lf 12349472816) (lf 9731940489)) (node (lf 62125695639569) (lf 1053944574500093992) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353743) (lf 8855491115348650704982) (lf 132506252353743) (lf 132506252353743)) (node (lf 958563) (lf 5903633724897170210836) (lf 958563) (lf 958563))) (node (node (lf 120409073901723) (lf 1053942377423388726) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076653869361651925142) (lf 8412580083304722071596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040009) (lf 1071944680097038368) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 6493974572352735019030) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 1080983766665396314) (lf 2886000675) (lf 2886000675)) (node (lf 106115624272048) (lf 8855419040162426601526) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976714698912) (lf 7231844327605877866504) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3457325) (lf 91269800181786) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3285391) (lf 7453376408669798318116) (lf 1138699)) (node (lf 33538393350181) (lf 1117010363385823256) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053962173398212746) (lf 8634103152771341254720) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315693613) (lf 7231817308207136849932) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570256915) (lf 131950724382744) (lf 891820490707484740) (lf 5570256915)) (node (lf 1080969475564880016) (lf 1053952271081603112) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761491) (lf 8855464099248444571744) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 84672327663636) (lf 1859795) (lf 1859795))) (node (node (lf 1279055281669750804) (lf 1116994970222804999) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 94905178124558541550665770) (lf 8855419034664868462636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 909831586588475454) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 7453232285785140805654) (lf 3162383) (lf 3162383))) (node (node (lf 10773096719422698307588) (lf 1080990363735162982) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15235342531) (lf 7379562422871689527354) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 7674593206973476683784) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522875) (lf 7453376403172240179226) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p37147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b3e2c492cd8df61d62965d0a125930ccc7cc52c7832e001a8dcc03f237146ce902824b23654b160cf80c6a58707841075261a4c209528b8c08d22e14b0625f8646a57f037425080a8a57b00ec8c947858f0a02a295dc03f23254ae607884b3018d4ade07892b5896a031a3b4c137002247e224ec053010e1da424e4003800601aa110c22101514ace1589204a563023415e80c688ff023c23f52af85e6031a956c0ed03a148ae054922b025d120e0478482a553064c04192a8a5570ccc00352a981f60ccc92a52a7a4ae1f5224ec49d00a60fb422884308f0702a43c1925700dd1e263c480a8a54b014c0a2812ea31316fc8c452a38efe02a2904d209043d4a6694c80a8912722d444986f6a543014c11a802f00d54a7e1bd83a8a53b0fcc220529b828a034c11b82ab000d48ce1e582e6a42716fc26c400780a646b442387c9043a001c0019212a35b014c3be8797246508868d68220a5331e14402c87f1009486e00580a924361d8294bc8470fb14a5602e81ad0a7e04e2949c10124cd20864058820a523201c3d4c8470f514a3e3c080a8a31302a426c91890efd4a3616186d2a51749f41ea522383c2488a096c0fb02594a2627b85930ad947ee02f91fa849f0214127528787360b541ea47f7916a1fda942c87f0fad4a0e19182a2a503038c14a82f6a4ff02240718295249149f64518810a4f707d41945279857e08a2397c72f0e8e228445a88b28f9b22343e65277815e02ec91751fb857e47ea93ac4f30b8520ee45a883a901b48b43ea47f58fea22fc40648a3914a228a939c787015149c61b383e0a3631f448d882e0a48b077c9229204a4df0f343b9c7730fe949b61f2926b81c247fa934c4b7018d48f606f923ca4cf01740d5834b026d49961ec80e7039d498e12892618152486c3e9525f915a1f4292ec0df00e9496e0ef86250445496644e87c4a4af22743bc524d80ae08dc926525580aa02a49158132a4a722fc3fa52518bba075a927c7d324620b8a03bc03d00ed4936016806aa2e71bdc3a391731121483e37b920f10b1492e0729249808a0262923c08500ae077c91a924584a2490e3e19241915e1f4a8d6d1ad0f8948fe02b9234a47b022401d80988ed3208405487690f1148ee3c180a89037227440d52398f8248d291bc7c9108e207a91ac1df043d48ce035800102590b9617280a8a46322bc3f2522f807a01d23f4c7e9015148b644e8792a4571e4c8d6c89d0f051fa63c291ad02590b963c382e50ecf1d9c3f451ff811247fa914c8ad0f1d489e02a802f01a60514912c06b240302a49008774a4470b2c02f8349045148861a48324a36746cc1705211a4221f0290fc1910259487645687c0a43722bc3c041678116059a90cc0af05ed485e0808136a42b1e5443f87c6a42704b4035878f242322b43ba478d915e1e32907c8bf1121481e0469206a41b1d9c3e4520b807601d2438c8b510e148263e480a90ece1e1a903c2c704d548160ef821ca4070b8405487e3240322b43bf51ff808602628fec05f059647ee0f082289117016c03d476d8eda222a233c04108cd47e607380748fe71aac3ab47718ee21fca8fbc1eb03da1c128fac1bf0b85203640683cea3e71c3439651f182b205fa8ebd1d70fe91dae451876b10220f328f7c713084e14ba8f6c76f0b8d47ae18583268edf214c3b78815079d47a68d080288ee71dcc40651e783c6011410751e5901a1fae45f87eaa3c704a419d51e184320ce244ac8950ded20e641c88bf0f55477e38c8756a3bb03bc1f247a18ede1e828edc84110aa1ff28ecc8bf1071475e45f889ea3ab03b417b51d38ada474637b883d114a2252418c8bf1061473e1c78391063209a28e6d1c90e09472e17a82ed018d472601180250bf9471e0f882c904d1471638b81290a61470e1638266a3830b1413451bf8e5a1704279c8a3114a213a274c4e9016613ca0f2c1e503c60e4a8dec38f072602340f182c704d146de25f91b6a3770ed41c751b980b603a403a518787f6461a8dbc53d232946d604784b907f6120a8d9c7c1236322b43f151af8166030c0e8407780b6039c03b481d903a46b643f8794a3570c3419251a9817202fc01451a78cee4696384860723471d1c42e88a5116d46860f281e70e09467e03084b90881467602d80ef08d601da8cdc0e72333067c0e75197896a46560d185baa327039c8c8c05b00e9463e073805b08d201da421c8ad1085076605680bb03a9074e0ec80af03a5463617f80c103a9462e07682fca31322b44175187811e12e423d51858bb61d2a8c1c5cd0e9546060d181d10b9e1d2a8bec08f07ea45f28bfc4b300c2116c1f9844288cf016c075846700ed45f6258847aa2f712cc2308440a2f31d1c1e688b3116a203a8bbc20d040e00a28bac73b08e219cc2b58747107245ce45f88b0a2e30b24135516f83d2099a328c73b0ce611c4328516d8e0e1cbc300916b9142216e45a885a8fbf1d1c3ef888d117145a639d84710ae1459e26d84e3018d1cc6383870f0e6145960888164a2c71bfc37d86430c7a0b3411447338e0e1cca8b0c7070e221cc28afc39d073230328aec39d073e2d928adc5030a0a00a28acc67b05b21b228abc73d060a0e8c1ca837ea2ab07a41628230a2a71cec2c984f70ad5454633c8492a29f0b6433d8282a29b086411d472d8e0e1cb28a5c42708a9) (ReplayFast.packedGroup 6 0x45ee0b69024900f01740cf81368ed304040b88f20844301d41108769100e401a864cec102da40c2403c7e300ba04dc93b87c88fc704043e4c7c902da05ac72a47c99d3205c478747c1855a03641e582e08f7b09443e988af0fca4a6c170479784ee09cc751478782da3aa23b4c03b00ba49723b2d2310fa5088602e819f0ed101d611080752251132695d907880f700ec8fc407580ea3fb484c90bd1f1a020c0c9837b056e077c19987bc80eb0ab42048807235a3f947c48eb10106064c07d83330992418c01f805b00ea01ec0758469219e123c86444c9819e015c02d81db04660a04019821d0f921f0442388ad0f0e1d943cb87e30152002c09982e307ce10a42648527219645ec86751ad855a02140ef91ad1ea639b41bd82550faa22743df923902da3da291cc27703be4aec7ba8233006607fa8d6c1df010a0ab40cb8333223e46b47418fcb04ee0f2c12892e70fa546b6199819703be021402b82ad06f609543ea87d3113a22bc3e28801240a4a7c11983cb232f403c74c903102e20c8c787511f8666077c0428057055a447c741827704a21f5444e87c5240a08cc8c9803f1fad447e199819703be0214156837b0f79201e02d8fdd1d5205b40b890151e32039c917412d8326015c199812c8f1f17548cb44098076037c8c8422184421e3c85290e11ff2431470f8fa121f6064406a81df010608dc1558057081240e40a2816b1e56201c92382510c361f543e9889d115e1de43c087e500d601cc05482e300621094942480784e62ce2224c057100e11243ba861b115a48e2403c06b00e600c4225929d223d10260c880d503be020c11b82ab00ae038440381431e5647fc2048271224e09443e988af0f021f9495f82e125224492403c0d503be020c155880704a21f5444e8779249a4a847958b39864641e2403c0e1100702241388273249241e23cac08316711e3e11088072132423c6fe8fdd1efe0ab41bd819300064b2c3c79015079605ac78c87950fb31f4c45787a590020eaa3cac085055a09540ee87938646416a3c7c085055a03840ae878f081242c23c7c7d3115e20043c092a882bb0214044825504a60774138924920b5000e07d819301aa014c1bd8085055a1e940ae859b2162000c0a2901501c21022001c19301aa014c1bd8085055a04b43c787950f2622b443f889d0eea000c3eb880304a60b5494f400380a602148d688470fb2000c12a459b8b3604cc3cb92d7075d166e2cd87a7a5320eba3d2c053010a1e943d3889d10fe1e4c3eb812d04a605140a18271202a49ac78c48078442201c1998fb4a5b70f2c1d5529b8792073a403c2b700ae201c6ea8fed1fca3d4c06a8237010a077c0cb929b240a001c7e587c50286227477d87d524d609c41284807856e020c0c9880703260adc04490bd1f12381c94d823701aa407400380e102863c7c021809aa5b3074c3d4c5d90e9510260d185d303a1088620482210f5242648478dfd1fba3aa4156808506f6064c13b82530fa622bc3c0880102da405495490b1259e0f2497152cf855a0eaa954c053055a4afc85783ab25230f24922c5dd03a51ea619992d91ea50886204924508121ea40418193044242648478ea9055a0dec13b842104a508860c9808300ae0adc1108e0d217a3e3475c837b03be03ec065802b04aa1f543e9889d115e1d8c3c987c50f02002c099822301520f9c21585270c36126c87391b780c21122110c2b70326020c110880786f6077c3dec25508431f4c4578801075d088615b8193010615947c48e071d624a6c11b80d5203a10843de81a30ba608840eb91b70b7603bc8658527219e127c95447bd83260adc06a8237000e050c78f90c1253640740158057010643440e985dd219e4afc3bf8323115a418c3de81db050207fa210c0fb056e015c0c980830aca0f2421090d10346174c11085bb0a4e0eb4099922d1005108607d82b700ae064c04183ad1006201c44e88470f261e1c099859b0151102685290e11ff2431470f8fa11d8e015c155808303be08dc06a819101f600ac13b8251248e1f543e9861b113a22bc3b187790f021f94005806f01520b8c2048421250b132c88f912122fe44923d4d2df0f5249167ee8dd51fda3a0c7f28057056e08dc040827724891ea696f808303264b740c98083056e1ea485e8f8d06f6077c07d8b3982ba4a1412a47a9856e1ea41e48b39046e4b4c869422180ae126c25f84c30442432c31290d49673064c0418e071b860dec94f80fb252205723d4c19316721ea4967823725a64b6c94d92e4a5cf22bc40083aca59f381c1bd839117351ea61e592cf25b603ec3d492e5a03a4b8e2e981d28f530adc02b819301060dec3d452db856e015c0418f891cda0dec90282772486094a967c2b70326020c11b82d51c0e370c1bd80fb25b52ce69678bdd17664b845ef82d916721a1c15052e18d4a1d6a96fd2df1fba0ccc7a952df8106064c96c92dda132423c7bf8ea9055a0dec07d827725b705741299285a50a1e9a96cc1930106015c15b83331f1a370c7c48e6d046e03541bd81df005609dc12a87d50fa6227445787790f021f94035806f01520b8c17081bd0896126c35f84cb1ed23ec407784eca5af211c40352d3856e015c0c9929f25a648123d4d20502ba1ea43e452d5856e064c1bd9205075e4b4e3e2889d10054b4686e82371c29)) (q (ReplayFast.packedGroup 6 0x22b6074920a914b018495c489d83164a9244ac2b1248d01be029806e80d7014c035407180a601c2036c05300d901ce02980728ca71ce4329464f8e72193a326c7390c9915be39d856e8ad71cec2b546038e12180a302c7090c09087602b821c84a30214128443180b210c2217c059085d10d602c843488670164219422380ae088a10fc057043d04ce02a8132825f0154097413180aa04c2446c4d322a10956042825486ff1cf41bf45718e7615c22b6c73b0ad90e0e39e838287031cf41c04253810a094a441c39b229d181e38486068bff1c242ff46018e121802440c05d245d21fe452889490d322944344835914a20d2411c8a510451fbe45287ee8f3b22943ce485d914a217243dc8b5116520a645a88288fbb22d43ee47ad916a1eb2005c89d00151efe44e87be90ab22b4951475f915a1d7a40cc8ad10f5205e40c88168fff20643ff47e190321f823e7c8190f9d1ed640c87b48f4720643d1485390aa214a420c855108120de42a8836905b2154416482790aa209a3d9c8550f6521d6446887490d72234435482b911a20aa412c88d1049217e446885e8ec722fc3b1486f917e21ba432c8bf10c9202e40588829093202c4244847908e2202422c87f10891eee43f87ba8ec322bc3b04747917a1d1a45bc8bb0e8d22ce4598746916322c43a3489b91721d1a44cc8b70e8d1bde44d86f6912f226437b4891912e1bda3b1c8910ded002e3b1800a8ec31d84005475f8ebe002a8cfc37b03260acc1d4518f858e1a941da826ea2df015c959516581f6015490f515580be49e23f2c73b25111f8e0d092648fa702348e347c1811a47023c0c08d238511ee047847a81430224050422980be08a223ec08f08f9120604784808463017c118422d80be08b2115c05f045508be02f822e84df02341374267811a099a134c08d04d109ae046826a8ef302348b7426d811a09b2221c061088504de02e8136827b017409e413f80ba04fa03ec05b00f902660448098813f022404f413b80ba04ea09cc05d027101e602d80788ed3022c8b24165811605920b1c08b02c505a60458168888b0184222444780c2111a220c061088108861fd919e815301048c7409d80be455203ac075013a4294870822120723fe40c490c5010605ac0548f2a8ecb46c412840a98202036402e8137027606b489380a9098f09cc83c832321f502a60ef82ab00ae09443e988af0f0202a4170c4ab0a864482110cff90fa23cac11081711d8d08863e88f2b1ff201ec70f90e1033e431402e813d0442065429f9126844300b411b80d501f2077c04182ab00ae150c29f91210efe449a03dc05d00f5027603a8221013a0b843b48fec85c70c8c83742e1855a0b841718fdd1baa3a0c7f28fcb046e020413b81df04a21d943e042e38f0e0b8c758816d20390b8e02b819301060ab402e837b03be1f8c12a813702761f543e980af018606b444e88af0ef21e043f287c501aa02a411b80d500ae4934015827702da01bc171844b098e1afc2769046a49b3b5425592398a863b3a91ac057254201ac902c02b06463a8a3e2cde302da36723c3c78720290b8617090d28eff12ac05492090efe1e0445688af0eea1d84037842300150b863e8819f055a017404292351df63f746ea8e83005a015c0ef80d5046e09dc12887d50fa6227445787790f8a1f94924920505c2045c1d38137004a48e291ac7d1033e017490b8137055a02141bd81df04aa1f4c45787810faa22743e287790ec6015c0c9802501ea48cc06a8237015248d424d861b249a05c4016800b00de10ac22584431d9d493630d849b1caa00ac005806f0856112c2218f32a46736cc0b88d9ca42f3aa40b88f188fa3067c3d2c05d242d02761108075013a3fb47069099217a020c0c9837b00a60adc0ef82550fa622bc3c091f9204a034c054816b1e42040402e8137027606b487784ab0a86439a04ec22100ea1e947f2908f1c0e020c0c98057046e1f4480e816b013a3c7a918c5f900510276080804307960ab402e8137027602bc04e50638646418a3e8c19f01c2423c02e813d0fa20f2486081d70aae0dba3e8c19f00ba04dc008813d01c208dc02b819301060ab404ec0d50112150c29f90cb21a212ac04e92028f4b088403a923100ba1e9402b81df24ba37547e587d11df6040409b813b1fe606b4802818d01aa02141569233115e1f4c128827324970c8c7eb52338f0202a425585431ffd1f9e021809a8fa30f2c0c6823701aa077c02b8085055a02240a3924d0eea1de4456889d0efe1f443dc87e7015209440e4923304e209cc2668fd72496400a92ec1df00ae0214156805d03260dec12a87d3115e1e04400927724ba040409b813b035a4a1406a80a925220f2c82484ab0a864102948c193259d4a160c982ad25b6378a93bc2ad010a077c1bd82550fa622bc3c087d5113a1f143bc87630326015c07c816b1bc6035411b802d015248d4005806f0936186c1f384230896110c820525d855a02140ef837b04aa1f4c457880103264b6c78747a5855a01747ee901503260dec1e5816b1e32040409b80af0f4a22bc3e9815ca4930354926523983be015c04287d50fa6227445787630ef21f143c0800b00de48d405484230896186c24d84431ffd48c603a91f9833e017409b801123590276138809ca35b038404dc08901351da675c8769100e) (q (ReplayFast.packedGroup 6 0x38403a92bd25a105d61868392806b42cc0ef808500060e8401a80d508421b046aa8d571d3209dc3b2924d0cf205d490046c1884200d485980030d8202c407780d503be0aa48e08d8522263b0413b802b04a249343ea925709a201ba6c2d205034203540ef82a9010a0e841ec9293253e1dd476a827700561d94926806f0cf205d426883cf1b0a361c93b4ed58342077c02b80851da639b40c8923906e20f1c196916f241a49cc3dec4a109461ef476a5239810a0954920928f09424b8c76a520583be0aa491c8ec104ee481492f8250a473068406a81df05520f6494f8775240a3954769802d028601bc7368451069648e409e52058eea035413b802b249a01bc0b884d11e71470606a81df055248148e0521f80d600ac76052058f2e068406a82a907b24a7c3ba806b240a487a94fc1df243a497c92dc21d04aa0cb41b883c6a43f0354924806b005639528e0cec104ee00ac90f47bd8ea63b623bfc54b236d1b0685981df006a000c0d0846708420804760446781aa0aa404282770f79108601a80d52166077c15480850006108492d877f1e1e40c494f80e5208e4a4c7b481912382077c02b82a9010a094492692410d82119c9475237a41a48da94fc4210006021415490b303be00d406a925b0efe1f9c787529d88be13b2942c7c704a1470613991c08eff015c07c802d02863da4818834b035604f42a1853f208241240ca877ea4b7108401a925b250a40c294dc3e920814a163cb91c0a4b7108401a8797201e011406a90b303be015c154808500063c3c924877524be094412a827102a6026442a80e5242b411c2518467894241343a99048884300d406a90b303be021400181a101c21084233925b1e4a050c7cc81a11a3e0d54193521383224a3c25085d31e7534761f984428843108468e4d1fa42a04da68ec46720ea1e5e06a82a904e6489a233c0e10403068403ac3d9039d00d685981df0552021400183a1006a01d46aa8d571d3209dc067928480eb080406e80cf1b3a3b4c2338ec903be0aa495d87971d46094401c80748403077c15480850742484c6ce8d1d1a3e09dc3b2924d2466080470a9299864637c2909c3a101ce1f8c9099291807e4642909c1df0552484c3cb924d1ae235cc760820120e900d601a924ea31b46343ea4035800600d406e84091c66385407081a107b249428e1c3c70e4246ce1678754806b038400190b30812131c6d980351be201143e391b2a29f0d2c8a751b3808a03840d081df055202141288765249a1f541e4925903ae08741968e15236638cc8e19184a3671b0471c82cf23660f1a944c7210ea94a163b2924d0402465a93cc1ab0f49080612887d50f7e00cc0ba82010cee480293bc8170e8d499627086daa4bb06840e75213810a484c3b282771d45496e935827125361d92927c4091bc54936154924f04a100d60ef82a904e600d412852478942128c71a87531c7100d60ef87d50f7e00d291bc4ab24e548560858326912f45bc90a9164906f0b3c0634035806a07fa266c837112d0b9e0e484cd05cd48be0728098a44f0774017921f84a24a9c0355213810a09cc0ee8764a41719e48b9520981de0742900c747102e0f3a1fbc3f907ee1c128e1c29b013146ce18e8392a29f499c09e810b072643861e382cf06c71c842d5875480eb1f543df81fe800701d4196800306c64382171c23505c5132607383ad807a46421b1c36309920eb48a751b1916e214c2e0514f9d6240740b68fe4875b132400182ab06c601d419681df229e1f5c40291b1075a3fe28d8c00300ea0cb40ef82ab06c6453c3ea9259043a08cc3eb8805099246cc81891b121f546ce8d991c3238f05b481c51c3a33e0f2c3e491c18646403a8d9ce991d8e46c61e5919ea29f09448a782771d05132626490d2a35b03bc2755151a402492288fc82d116d132600182ab06c601d419681df223e1324741827704a21f5492c821d046608dc7eb92bb1ba913260ef82ab229e1f543eb9259100a0874119823722a2132470f5151846e08cc8cf83c9233637c496883232465447e00181df05560d8c03a832d22a23fe47418f5304ee447c1288dd50faa08dc8c6d25922dd45460ef82ab229e1f5c402912905560dec0c983aea29f0954128837b04ee3b1a1b1c00300ea0d8c19690e1a1c23fb40c990bd10070dec15981df06b50d8e1b190d28f8f09c404c44c7808646b21b1c0030556102403a832d03be0d8c3e38e1f1ff240e411b816b22de3cac3e19241098e09423e3c1df05560cb43e382371bc637541e5837b233e200612a924110011f1e0ef82ab065a45bc3e187c72482201412a837b075b3f2c1e5818d07590d8e0ef82ab065a03841b18e1f046e45bc3e19241100609421b1c32d06c608cc11b8df1084301148d6436381c2077c155916f0f86490412a825106f609c41398fd7008a02621adc42104a9094e1ad86fd06c5057691b8430800701d41968fdd214a423c84c837b0566064c0018ea904ee108412940039fba42940c9908f05660dec84c8075065a10246fe8003202a0f2c1d4816b10023c64920825503ba416c19190a080073f740018f7f033e064c1bd80e10566073c0ae83c90fae20141d4459b8336166a45fc05723651d961548764917b015c904449d894a127245dc18b244d22e602b92d4916b128490948b380b2496a457c0ed2319) (ReplayFast.packedGroup 6 0x3e82230d0b300060b0c79f84611c3e36741bd842105320e4475c4461a17a0b0c15881df010a015c79d8f8d1d8e3b643e4837b007a0954920928f095a3b3c23080789e770b0c15881df00ae3e3479d8ed2a17b064c0c49038a0c71f241bd888104aa39b43ea901da45a04b2210d23d0132378c02184209e7f000c79f8fd78182073a7c6c03b01353cfe17483dd1d8248f470a4f3b810a3b1c76c837b0326128c9304f338da21d2a790c2970e953c7e1ed925c9dab0f241ee919f065a1f449654eb98cce295a6abc5db05321d2a44ac1af078d1dfe022877e8f0f3f7444a87870992485a45ec2f705fe1a2c1514895800a000a1d9c3b3018d1f1e16081af256d1dfe14a809885cf17cc334400580b622b2001c00521ba001400190c081bb12fc3bf40758bda19a2001c0051fe6000c0b68074800700147f980051d8201d40c480d9010a42cc1558057000a000c2048e15046e03740a381451e4a3e640d58101026e04e494a832d0a8644548b79237221103760c480cf01ba08dc06c8f99035604043e380b101ca444c173807308a204e42a191088f8f08dc02181df00ae1f1c13c91128f8f010c06c917e81bb033c11b818901b2037405880af01ca444c173806b0062148488042e781b20214155805705cd037611b80cf0086062406e823702421f1c44a42e38a7a12fc22040cf82d63c92002c003000a033c84c8fed1d7245ec85e8fed01063ae41ec87e31c1a032c01581711e424a4c7c6819101f60b8c0d081df0562015c0e981cf0bba174c05880b321da43bc94f84a10eea48ec45e806f0016186c225842307ce110c87340cf800a033c6ab90069c734a4c72a4e0788d2222a6abc16d1dad119e8ec884b0b81033e85982ab000a000c6ab8fe51d063f2c0ef8277019e068412887d524ae1f8c6ea8237005601bc92684d108ce03bc8014d5780ea434a002c00521e122ee25984408bab0c743824201808a026a002c409000600148478fe51c0e0aac041823701aa080478f92931f12064407d84c7203a418c0a2805703b64a8401788bb0eea1ddc3b0849b245248741f3812f043e149c216861b236e432a100cfe5040205ac80e42018402433c0728fe501aa020c1558057011206841ec87971f1206440a192490eea21546ab90d5095e43442ea81d49aaf126c16780c700c21d4c86584ab21a1080606a8fe501060aac02b8201203a06240a392490eea215425184a121aa1d4c868420181aa3f9404182ab00ae022407082010f2e3e240c8814322a11e5e1ec80e103421df68a781d6840338e424f80612195001620490b3000a08cc11b8df11baa01d419182008ecf0a6c3a5427981ca026a100c4211ba9001600280e52166102400182011fae001407282012166000c6ab8ed5252609e4265c1451f6909e6021818901ca03763e380d901ca077c02b82a9010a094492687d524821afc92b928f00e6126c01ac44b09d90016859840901ba03840028233046e37c46ea8de302d60c8c6d9400581ba03848598409000600d40028d451a8e37543cb81df05520e840a392490eea487492f821d04a2095413a8279060a0e0492988b0800b037407080352166000c0028d5685cf1dd43bd877d10aa4a7c3dd876707920b9a002c1890192077c02b80052526132c0029293112a09c46c3c04301412086013841c800b062406480af00ae0aa40428d871e76051c0a28ee5069604f42a185271e66127c22888550f121dd441080049e77062406481df00ae3cec79f8271113b01140504035806a3f2a44ac18901b2077c02b82a9010a094444a8f3f0faa490430d8fb124ae48b494780fb00e6227424d84250896149c22391349b0f05ac79c40dda166077c02b82a9010a102404480031b0e08cc11b8df11baa38cc02280750312037441b9273252e4a12842d1a1041d361e8598409000608046c38fd79baa3f5c3cbcefb25263d4c0a2879724953f5e0ef82a9028e49243cb87751fae497c02292849b0f080485980031aae361c0088043008a499c79d8147028a3b926c3c18901b2077c02b8d8725264214265c1451f62132c1918f7489970aa40428273005e094492687d52482495c94784cb00dd42160ef805706461e5c0c480d9210a45fe3e38f3f85520214128924d0faa490492b928f099601ca6c3c18901b2015c154808501123cfc0a381451e723b9402e834b035604f46c385270a8621543c48f330eea2084228800580de00142174f3f831203640ef82a9010a0224467928500ae1f549209257251e49246c34f3b8f2e05ac78a4ed582d63cf2100c003006a08047e54e39894238e40d790d09c73126c25180c7059e4352716c7ff0ded355e03a90b30006355c71680df01ca38cc06c818903be015c1548085248e3cea716c003216601d46ab8ed501b206240ef80570552021479d8f3f1c664a4c6e180fb2532126c0ef805705520214139889504a2493430d87d50d3238e43a98e35095638b48bf845f1c4a110c01c83e700153cfe04481df00ae0aa404288371e7749cc94b825104e64a6241bc49b0942127c2518e351c5a38e40d78061106d3b5602191909b0f126c79c84a109463cec79f81af106d36168d983c69aaf1024210c16b1b6501d68598003006a08cc03a9197046e08cc21084c91be20c8c96844218842355676086c182e23c92210c7e3246501d611b924f0342)))) (q (q (ReplayFast.packedGroup 6 0x54e357875481bb03b492e40cf83b64a84908821c80e70c2c1924007a1a642cc0018421000e401c1608073030e06240ca80cf046a037483a9031222a03b41ed82f7052e1d2c2e781d481bb01cc0c48191019e08d406e86c107ae01cc0c48191019e08d406e818701da1df4736854b02a503761b88428819f01cc0ca81890562077c04280570f7a033c86a8e99209200ac0358775243a497c91f82550c36056c3af875307ce413431280dd2081033e3de877f00e6061c16082b107b6033a3dec77f00e610a40c4818705820ac49508775253e0f6c818477f80e606440c4818705820ac41eb929f0eea4a84035802b005a0dc471c8e6c86e30f5c16092811eea1e5c80740738562077c02b8073222e1dfc05780f106e21ef40b68d1c86e30f5c160808524e648ec94b922d04aa0dc48a883c7065a45947da4d1d81e203b490a47bd8f7a3b4a3bfced7106e05b482544618eea128442a40cfa53e1dd490f407388c20ac4039877503be497c12882710efe40c406780e323fd1f1602e81ab018d1dfe03987750562077c92f825104e2038c16083d705ed01ce07182c1254201cc1eb877f20e9118616082b107b606842308775253e08d4039446187b60b049508072885349fc83a4073a502421a003c007200d00be39085ab0eb1001e21090b30006001c07180ed20fe42f415881df06f6095403982350d81001e0018007030e064c0ca90bd21f6449c1ee85d303ad001e21090b3000e08d4001802f08c241e421490fa88c3000c8598421000e08d401784610d831f24360832321911b06751816d201d118685982b103be0dec12a87d5245a04b43eb8805000610840038235005e11842a58f3f0fa1152e11a8f7506463e62230c42b1aaa11260cf8424885739b40a9c1711dc900be01782b103be0dec12a87d5245a04b40a9842b24fe403c0b587e71e2910ae0cf927f20ea10961ee81ce82a749fc7ba4007884242cc15881df0006001c0c984251d8e00ac0a94425832642f415881df08c249ac795802d02a701ac3ba925f02a60952003c0032166108400382b103be10ac039825506f63b1c015806b0eea48748b7832d02e23cac3e891c680e70ac404280570faa490492b9259251e01ac039923f093600c4015844b084a186c7648d1d1d9d10ae00190b30842001c75c90fb1d720ac4230842b20721b0409082d102d63cac5088b390562077c91392a104f61dd490e925f22de48fc12a871506fa0cec8f283cc8857022402e82b103be021402b819f24d63cac07c802d00d61dd490e88550ebe48fc24d83e70856031c89082c3089244ac2a584af224d1b0636087c520f641fe8e38ec6a0f70ac40ef837b04aa1f243ea925700d600ac91a8ec08f8b0ac475c903902d61f147954eb98562077c042805706f609543ea924124fe495c92c928f254201ac039923f093600c422584250c3641ec68e907e8d830f241ee8eb921f64b4c1968ec10fa21b0275cc3dd0efe43ec15881df06f6095483a87d524ae4a82003c2b103be001c7d0837b04aa1f5492b92a100d63dd4015917a805f1dfc83c400785623ae4003833321f603ec01790790efe10a6763817106463caa017c2b1000e0ccc0ef808500ae00bc95087752452487442a875f025e48fc24d83e70a4e10a430d91b7224145ee93f8e6c8f8b47fc230c271052a489c83c4421a166000c23084211baa03a43e28f5322f63fca3f1c6b50ea91f163f180e900b60b0415881df010a015c3e282f705fe09c41289241251e126c8cc91c1200a06bc83191b2a38312bc25090090d9e400a8d9cefb1f96031c044919f82ee3a0a8ccc0e900b60b040d091988fc7062c7e587e31fe54666063800f2325418e07483ac8f8b0f5c7f94421884203a407180ed0f89108683184211b8638540d583d7252636cc0b5877d1bc5108670a84211b3a20dc0b68de2906f0f5c92e442187ae46646f1808903220ac40ef808500ae10840b582711b6609440219241251e20dc8cdc2791c6546660c882c10562077c04280572332432e865928ea183430417b519983420224160849b018e4376006809aa0c74374831517ba4ce00448c850dda2f643728cbc00f232145fe2f68610a1bb024486e517b8122439e1ed82c1257622f2831d06321cd45460d582c107ae0d2c1e3514f8d0643be3528666a1cf102486ec3ad0f9143560c481911ed1418e831807b1d82464c0089266a1a30ac40ef808500ae48ec9399259252e496a867d2bd1cd9418e0d082c10fc63e6415881df00ae06448318ec0a1970bdc92090c184e20942831c05b010a022491e80c704e2126c93144618006118407480e301da1f146ea446188c2401a7c6c3dd1fe51186859800308c23cec440c0910562077c0b687c91bc640e41bd82550faa48b409688811ed13cfe19683ae9e77024415881df02e23b6470f923306f609543ea87d7245a20140968ed52332370a76cced909923caa76cc2b103be0dec12a87d50fae48b4402812d1db2466c1ee8ed51e493b662648ee488c3000c85984611db236746f1816b0fce36ca76cc2b103be00148318ec688c3118485982b103be021402b8ed91c3e36741bd8193011209543ea9241245a4a3c096849b1b8601749624ed9a1660ac40ef808500ae016c95e8ec706f6064c12a87d5248248b4947812d093639b40cf80c70722237275cc1930322) (ReplayFast.packedGroup 6 0x21543c2920d252e20bc422825504a20df413884d922de48fc1968715067604ec3f685270a86167489085670c42224a26cc06905f61afc26c478783be015c03d8803065a04ec2a186358c6a128425591348c6b450c24f9136868f18bc31a8704844742f415881df00ae021416883af020204dc09c832d0a4e1ca494a8803224a40e46be8d7f224e12842df90fb24e621543c283470a76150c9069297105e21143829121044609542ce85e108a222cc313837d0ace21fc26c888907cf19e436343af8c4642f41f381bd03be0ac41bd82550fae20141d78f688c4740e40a28fa087cf0ac40ef83e68c3f3cf40a3904a8b3f499c8a8810b0725133682384a120910f9e1bd87d904a90a5614a8f69028e3b9214ac143028a3c3a06ec0a300060a5406e90031f1a1dfc07680c1018606840cf81a31ff23d4c80283e7238212ac2ee84f108be3ffa06ecf8d099a03747fc44cd9f1a1dfc07680c10346401425083e7033e3d4a1f3c2b103be015c042819721950ace0cd86a10c4a187c311859f0b4213dc2668532852b000c00380a3014e0a541f3924505650f9e15881df07b60f9a159c003000e028c053829501da3c7c15945cf8bfa1c12159c5cf01da0ac40ef8057010a1dfc0608187033e068c3c391250566449a3c9d29721811e1e15881df00ae0dec03d82550fae201436083af86660eba3afcfb109463eda2e7c2b103be0f9e1ee83e721f50a5607682950856067c3af82950856067c07690fb039e0ea61d48d54852b04b40768f1f052910ae2158f98852b0a546aa829521f603b41d4927f0b9d1dfe07681ce8753077c158837b04aa1f5c402819307920ea419691f9259110ae0a18f24852b03b41ee925d01da0ac40ef8057052a1dfc1ee80ed06f609549208787089210aa3c3c08502863ce490981d2852b0f7407682952502173c3bfcf2b028611247d045cf8562077c02b837b032601ec12a87d524b2173c0e7819f03461b067d884a11f65173e0a183331e2a08d48b7429581da3f5a053c0a7052a38da2cdc6cf05f5152e8db846c884711ac03e42958006418c14a8fcb1df600148cf429588121f22053c0a30562077c00180ed014e0a542648dd50846073c15881df00ae02140c381a1033e068c70f8dc31c6a0dec1a8c0fb0666166c3ca4295852a04b470a429586a20a547f944298e461d521a8c351052b03b41ee81cf03a601f4060854a814f000c07680a30562077c02b82950992375471980a7039e108e1ed8e1f07cf0dec4008ed4852b000c05182951c2a000c05182951fe6000c051829506a310246aa429586a20a546ea435187ba056c07681df00ae0a5405381ce8567128486540a7830e06840d18e1f014e38d214ac0ed257a46e41ee81cf018222f20adce3320063ce495e81711da5028e00380031fba1e1c6fe8053014640540698147028a428478c8f7f02024a4c94a90a52162056c24d84a1095642bc855854308be04ec2208279868e0d4410ec3ff07fa1c120add015031201ec0ee905b24fe1b02051c7871bfa001c00180a301ae032c8578ea902b601c478c415b81da050c8508f7f07ba067c92840a3a142000c05190af025b0f7492240a38f0e37f400180071fba014c0518f1907ba03b492e83dd01da42943c9819303ba01ec25081cf034642c2053c4a100f5028e0768143214211247bf407b810a0acc1bd9260800f434c003900680e3010c13c4007800e01ec0658ed7000e01ec06980c92166000c03880a701463c7c82540a7846a056c9358295210d028e038800700f6035c06990b3014e000c051903906f6173a051c1df24d609c414c82510faa48b492c916f065a1f44051812d259643ea096c3dd230a074a051d125025a3ec2038c00700f6000c051807082b749fc80740a381a61dfc8254071800e01ec06b80d32166077c05180a700ae000c0ad90391e1e411c1bd80f9005a09543ea925724b2002c93f83e7201e08d4038923f0896108c30d877d2081056e03d90b3000e029c064800302b608d4214821d24fe41e210ec1df06f609543ea922d025a49fc2248f7482b7001c03d80d70146029c06490b3000608740ad8f2501f200b487d81df00ae0dec12a87d524ae49640058071247e0f9c22584230c361df4884415b8192029c06b821d07ba056c0cf81d7230a0a643688300901b077c1bd91f904aa0cb48c6415b8192029c06b821d0146056c07c802d2252077c02b837b04aa1f5492b922d24b2002c038812d247e0f9c22584230c363eac3bec4b30885056e795815b1dc908760ef912506f609543ea922d025a3ec4224911280f7401c00380c9000601ec10e877d20c636740668de3106e38523bec0051c6d087610e877d24651ef63de80cd01b63b4a3dece9901a2411a3bfc1a107b603240e7477d8192439c3e4421d8192001478f821c8ebf0f6c0e745cf8722283a210c4c91c2901ee03d81152166001c05380c90006108444085cf20c636722e7c0032166001c06480a700f60454210804320c6378c06d919a88433cec76c84211c2901ee8598007014e032403d80028a97138417f407b80f60dc63e48005043901ee79d842106e23b0403d8e1486e3077c1b8854a8843077c224854b257a3b1c2108e6c8a97077c70f8dc308430dec096880d04a90dc6760923d04e209443ea90fb203a3e6210ecdb302d6378a0adc333112d)) (q (ReplayFast.packedGroup 6 0x1c127bac2bf1e793d5637286f10a5d3d4e33a824b1162494c1bf41ef83de07c43824f3f8e0a07c41c9484d907621342e14f3d83c208aa79dc0f109dd3cae07683dd05ed3c967ee848b1fb53c7e0d3838902c53c660d080c69e2b03b40d180c69e1f13042234ed9857a0a2c76ac1e304cd3b4e8ad8d7e9d9f19dc6a34ec98bca45b2763c6071d7745ac3964eb987360f3a70ace15018e022c1c94e51891212147284ea387360b648bc4425884a193a74cc6c71d071db44534e398bc617a45f6462f88f619aa19fc4c10ea90cde19b86e9067d0ffe29e83ff0eaa18bc2214e3585820bda70fc853116d385604682c7018d378e16582288eef1d843bb4dd5901e0f3a6e1c055245536ce02680289aff17d46bec7270e0935ce0d28109027d35c629e8d57897e111a456c4b9115935560d38389058e0f1a180c29901c6026217cc30101620be26a3c5e30c0135162c7874a9a3b141c2c14b398206058a45ec36906bd22d61b683e491671a0c3a548ad87f6110a44bc85d10e5224634486da9103226c3b686c8908b1c0430b44498ce2112241bc5010a4920be1058328901b0c34194480590522132401c7290a99200644d88750ca51f6612f83928faf17b433147c58f6622da3dfc4f30e591ef6450872c8f2f17c42f780288f2b14042c047938b161d2a3c3c2eb255d1e1635880c68ebf49f41e746c1859e1af2313c6850e95188e336874a8c430bc41f1461fa4a61eaa2cfc25f0cc9166e3d787b51146159e3a386e30e59151612f84d9861a0e32266c2f10dad132e164849b83c609a2224c087010a0d62215c30d076a1d643ab838d0592130c35e4425914621ca210c1b307c50ebe0e0818087531f941bec35b10790de62c6874a86e31fe41adc8a30e590d662f2865286a312f435e42e18112038406342b387e6117422042958c5621ac4484279808e026a12ac2790322095213cc2791ea206647fd4279832e064c0cd8f5484ab06540c98fa28447035c06580d51d7507fe0d180ef256906c62f9866282b73a64247903c825b0b0c36784b70d7903e60d2810902c503762bd876881a31c843ab40a7821e0c340b140a5834a04da051c78d023501ee0818075833a058a033c20f061e0c9a031c68500e9001e0b1816702221602001c00321a5001617d80c509d9000e0038003014601ec064800500ce034c06b8063019602948238e9920620ac40ef805700e23f2c14a8f0f014e167c81c40a781f202141bd82550faa49fc3df800b201e07fc13880990022011c13c929b20790296052812d1fe604b405380711d81029e096842b1d82067c05390fb07524942053c089033e0b041ed87c503ae137c6ab82fc814b3b4c88983dd014a3ec40a18f3924d60a6496c40a5a0060ac43cb880d2249001603d8003000a02946ea8fcb00b603344568e82814b0014001837120c638da002c0a5000a1082052c0051fe600140528e15233a00ec6aa40a580f60014111800508123852002d007000601ec0648449000a04b4001400580f6000c05281b301b61ef40028e32814b01ec00180dd014e01ec051800308420294064906307ba370c92e82b2814f01ec00180dd00f6028c00180a71c2a102411140a782b6034405280c907ba06c405380c103420acc8dc92bd11790ace15881df1c3e0dec199835a8447444c0688ec08363433c6e140dd9bc600143de40a78192109203dc0a30562077c02b8085000e000c05380dd00f63f2c0a381451fe63bec7a9810125264a547fc9005031a088c80181b1018209e47ff84ab24e6483494b825104e20b8407882b11166166c80442798a86117c09d8279117506c60809295200a0ac402b80850272150c7ff84ab24e648340d842239fe6051c77d81451ea64a4c7fc818d02024a548028d471a8a0ac40ef8057010a12842df927310aa1e149069297108e20bc422825504a20de413882b320120b0c0d880af09b245bc196813b0a4e16820d8c101026e0cb48b78235249501ee06e80a7000e187c03d81b12526445a0d8c4cb209501ee00180070146029c06e83592252088c30f807b0362040485e880305c30cb409d85450eb101ee85e82b103be015c0428351020204dc09c832d05c201ec93990fb241a45bc11a8b3885c3200c170912686a342f407881df00ae188c03d849b06a205147d984af09563edc7d586cf25390d461bd82b103be015c0428f6906a241221acc0dd000e028c05383590c3d0dde2fd923086b318841d742238562077c02b808504460b041ac80af030e06ac0d7837d028a3e64360837686fb0b0404284cd20620dde93983d70f250d66111861f0562077c02b80850ace1d7c0809293026e04e488a9031222635cc6b8835506b2149c29d818f0942150c38292732476215488485e1252e206c41784510866189c2178255116a0fbc1be837724151d7e16082b103be015c04290d5209605147d88f990d823ecc1eb927310aa434494b882f00d2094445a82710d7e0be22b3c61f0ace188608092948acf088c16082b103be015c04290d50ace49cc94b884704a209c43af81451f320f5c3a982f90c423eda3afc1df0562021402b9273252e09441388847058240c41eb875305f24134310c6bf0d39159e90a81450ea61d7a111c61f0562077c02b8085217a088c06080af075e048408081ad0f0e449481c8d7d1afe449c25085bf24e6) (q (ReplayFast.packedGroup 6 0x25f44bd87c90c961b1a0adcfb306da27544a38371125a1c4405b808f0112023400f808b1b9a25cc39d8229122625dc2c7874b0cda1a1c346868b12f625e4191897d08e2179414e872d20f20b441eb83dd1142229c42d876d0bfe1b24203815b091e05bc4ee4913811202348b088a910a60c8c46e829d037e0bc42e484d312f9211e3a482a086e30db44ea8371128e211c48587110e0e023c046839f22c2228443d873912f6018c4bc81f91f45211e047808d0cea19fc4bd806312f11a7e2c58ef2895312a434f884724e52426780816d1c8d0dc67d98089011a022c1b889091b9a244c0ac80971ced242604680b7003e08a404489db0646374472583dd07b2242404b89171b2e08dc75349db93b602dc00f822904e2003c046808b1fa241446e789eb20c1373e045808d1fa202dc7958e9c93b702dc00f822904e202346e78dd1212202dc044808d046a276c6cb8f2b02da376a6e8c0ab232d373e046808b1fd127ae11b8deb23263a724eece5b1cea0ccc73e495b8112022c83a8e9286e30dc41b689d504961d24047808d11a2199c35989eb11f71c44386895a91a30e5c39e870712c61c44340872e86e33ecc1b689d5072e1cf4138808f001e023400f837107ba0f648c988d11212092c73c88fb1b9d242605b801f045202340458f4b1fb23f847f18dd1066624224edc23504663812484c237121123464688089011a025c75949178112023475681711e3923461ec83dd072e1cf4138808f0112003c046801f04960dec4688ea111f7083c03189630e220eb2468c27d04e63ada1d6c74b0cda41e21b8cfb306da27541d688fb13b63c1447d83970e7a09c44ee83711ffe05646e68fd512a50dc647d89db0e961a241b88e9d011202340fc891711a206fc04b8e8c86e302dc00f822912b20dc472549dd84e202dc05589dc93b709c405b80ab13b6277645982fb13b9276e12589da93bb27744f587111f9d27ae340907e93bb023c046808b0b0e161437f866b0ea60f8a4edcdcd13b923ee13880ab011e003c046801f01163d2412589db1cf2373c107832300c6464447d89eb037e3d1477681431b95276e13880b701560224007801f01160bec3a586830d12248410789db13e93d2605b82710156023c044808d011639dc7f28f051fa20a047f082fb1e6612247f34f058646392a73cc089011609f41398e789d433a8413b9068875b0db44ea83970e7a1d2c33683ad1e0a392c1258f4912c63f5638890789e9309c405b80ab011e003c046801f00c61a0c10782fb1e913c161b689d50e9619b4779908f12a53bce047808b0b4e1612725c08d1de6392c0b681711e09392e7798089011a392c0b58e8c9d3b02240468e9d02da40321d6cdcd01560eb400f8323016e08a4044808b214224244a98159012e3f5473950a18cda423e388907f872e41ee39e90798e0e1cba7a4c089011a022c0ac80971b9e39e41398e7693b7025c0fc8e7286e309c419180ab075a373405b808f011a0dc41eb82fb0d121a0c4ed8f4913e90dc60478089011a022c1f183a106e2018c341891b13b627e404b815905ae39e21b8c08901160dc4125892113ba025c6e78fd59cea08d46c94371860a1c441cb837106fd3f4e238856a9b9b023c045858d1b993f3e0ac89529c8b3b74722816d1dbd3e2638b91e293ab3ecc4c189d502b2278c2c689831f6627540ac89e3011e022c6e64f49849611c48628f890666423a7a3c5e5049611c43294dcf811202340458e731fa209dc7e94dcd8a02161a4eac08f001e023400f808b1b9e09c44ea8dcd0646083c0318a0704963f8c1ec8ef29b9b27546e780b7003e08a449480ab0112003c046808b120646447a48e731faa3d1c7e88dcd04ee0f5c1ec81451f813d26047808d011607e44fd8063140e092c6e882351fb127566e78969016e02ac047800f011a007c04589d5045224a47a481f913f6018c8c88a071b76092c7ec4dcf873225a418289451b9e41e27a4cfcf06663d1a6e7c94512d202dc0558089001e023400f808b1206275414e83dd232208a44948dbb1f7a373c0a28f489b770ccc6dd82351e8d275605b801f04520e844b4808901160c8c4ea83dd20eb41d41998edd1e8a05dc72d49d5925202ac0079191120602d404583e303a200bc4ea81291e9236ec11b8f4ca0f302ac044800f011a022c1c087f910ba240c6e982a1053a19b4346868703ea27ec7fd8a069ba70f5c1ee8f5123223f140a28dd2a0eb02240458fbd1de205dc73a504d91361db436250498d0e1d2a823c68b0541410633a824b0706193c81ec8750ff540e644d901d90be17fa779c089011a022c73b8fbf02ee3bca80ac8750c9d403e390853f0eb1402610582a29ea71cf41cb8f5293bb05644ee4f8d811e022c7c65005811e023487750038e020ca27ffcfff140a19ec4a04fff8cde19d44a14ffb8bca18027fccff90cee19c45024ff993ea19bc4fc4f0b90223bde45187329d2702240458e4f9dee393c78581711d253fce3fb87ec9def3bdc7e24fdd852e0bea7edc77111553ede047808d0cea19fc4b1806312b13ece00e80b5026d3a160bb816b1d093eae05b80ab05f53e8e383872d11423e8642d887b0dd6180277bcef702ee39f2727c16b02da393a7c6c5070b6216227bac2c503d208aa28bc0ed1eea07848aa8727057e083c17d86890bd61844185874b0a2e) (ReplayFast.packedGroup 6 0xae410f403b8076037a703c0411c0d391e8d484429c8b13042214e1d8be619aa702d029046e405a6f5c3f508f5376e3918756806700cc15a81dd04fa002c3ea82509b9f47dc1144cdf8a12336e201870481bf037c03c4c6b838a273e3af87328ca3153c32846e7897a196c201847c8ca31c3438787110e162f5466d86511992169c3ac875513be0e841de86910d6631ac6148cdf072a162c38386730dd21b8c372874711621ffc43783810c9a054423785848ca31c343878cdb0e222f54374870b0dce1b8c38389cf18d619441d083bd18520e546ed85910ea6373c2f98deb0cda1d1c45887ff23b20dfc2b5824108de19aa6f5c5f30dd21b9c0d8866508de09042b591db06fd376e38587550d221acc66f86e30dca11c43398dd3913621d43264dcfa2ea337a328c70f0dce1c2c388870d139e31ac66d8bd50e0e1d643ab85910d221acc6e78c290626337c1c6838f048205448b486511ba321d441f4dcf99be0e548ba49cf97aa336c1db89df0b5e1d5c35d85ad139e273406381cd24e136ee02f822b003e031a6cbc8a110b617fa6a4c73b060a05648e94a058ada20e641c818094031aac4ffc71f0ea927f627f89f98e521c124ecc67d13b127d601e888a93e317942ff49df8e460edc3ac48ad8a0e1604456854c93b310342ff4925873e24924e5c5eb0c2125962f1867d0bfe24e6249892d905a2182492c681012e226c415849892430c4408e8328911b447c446441188221064014491f808e0282173c08f011a0b9a48dd1071c3a113c88848fb82b61a7c05b801f045201fc48b815b11f62594492893713fd23ee03f891702b6023c044808d127223ec48f80630d0e19a448d82a10546199c2f0867705a207d434886c7138e180248fc91f017202dc49086bd0d26447247dc8fb00fe245c0ad80b9016e023c046892d2186445c39688a110b6272c35e89fd0c9644724e5c08f0112023403186870cd227c415185e10cee25660fa8600925b02dc00f822900fe245c0ad80b9011e023449b892d0d7a018c4e5867712b124b605b801f045224dc496911c939724b40478089011a018c343895905420a8c16881f50d8e3b3c4e3c85d111124b6047808d0d221a4c4968962927302dc00f822902b628044b48929126f0864851492d8d0e199a474cf8b21260ccc86c407f80fe056c4968089012e3b12472c5910b891a7e38c873680ff01fc2ae869e91a3174c3ac469f80fe23440ad89450112022c04b869f11ca278a03fc8d100fe056c6e689e313ea2512472c1591cf5235e38a85e922e51fce38f87f29197184c380832486e307e4303407f86e201fc0ad8dcd0aa602e405a808b138e16ec4fc43719b9a01fc0ad88d71196277c047808b011a000c2b480b50156022c2a989cb06e2239246bc0b50156023404588cb0aa624dc4e588e503a2092c0ac81bf1f7d232e2a989c6848f19cc7a3424389a21b120aac5e30e1245ca04ac0951cde121473440958912122c7d340938e361cda03fc527017202d46e685bb11ae056c7d980ab0042022c2af844103a2281447481291e9e0654047808900fe02340ac81551272232c4ec8597037e3d7472e8f691ece090c1238093012a0fb490d48e991d2164c4784a0581163fdc502815911d128160948f9c93f305647fb49df816e007c114495789a646c2495c2fb07c9235e468896911ae24ac4ef49538e060c9a4a7ce1f0b8524ae0ac855312ae15944958fb7072e1cf405c80b5011616ec4a787e50b2621046a488b691af056c4a9815911ae24aa4a9c69f12a527d60ac88d78112022c46b49eb8d0640124edc6890e952756450916091af025c73d48d191ae0e5c383873d11a22754388872d114221ec336867b0cea19fc4fc900513e927563838fb712f321ec4adc8a10e6524fe2f986b30cd52346047808d00c60e5c383873d11a23edc4b188b110f6092c43788a10e5a1b9438586e90c9e3d4c34883a10ead2346047808d00c60e5c383873d22c2228443d867511a124f67848ef502da393247fc3991281235e495815b1f66373449c808b11ae05647a78129126e153c46b80b50156022c49e837183a206fc7e1415b9f660db44ea837102b623fc49f892a92831c4483d493f87321c4439e87070e5e244e047808d0cfa19cc49f8063128123fe044808d12260b441eb88ff12f2256c39e89590cee0e644ed49df9b9a254a4edc70720f221ec38588870d8e25f6348875692f3244c05b801f04520f741eb87110e7a1c1c4bc866d07321cba4bcc089011a0a8c191894692ef0224046895b8d1a402247fc0b7003e08a41ee83d7122e02240468965128e23fc346928291ff245c1eb83dd128e022404689f9064623fc15149479c963a4c1bd895a91ff245c49283d70e7a02ac0478089001e022c3368687052e28142f28399232223fc4a3885f0bfe101c6e689df02b227747928dbb1ba5251e383889a9227022404682a1053a19b434681f50e7a1c1c48586e50e22256430083992345242e39e87c9873241e20adc36d13aa251c38887bd06e224b40ad8fb306da27544a38711016e0224046801f0116216c114890b0e5a229c3e6876d0f9207d448982a105a20f5c1ee823b1d26256c1998e4502d605c472e4917811202341789046922719b4343868d12f63fec4bc47c9811e0224046829d05460b441eb83dd05e219b43438e4b12b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2407d8e231bc236c42ee8e2f098e123c6cd40fb80b638ac02d80fb0bba37a207dc44d1e910026000806100b638c422580010b1e03ec2c881b30bbe0fc40c7805d00b637246d080cd00110fc605f80ad07e213b2004c0810c8a000407d852b0aba12ac6e185bd00b601446908db71a4638ac28f844d1c7a1d2c336854f13a6002472186cb139a1ccc74186c49b87000402f805b1c050006030805f000242b47ee8dc31e123cd62eb874a9e1302fc6e180ad089613aa6e1cfdd1e12114c000806122163cd41919081046a01740308fad119e0514821874b0bb2370a7eecf0908a60004225806100ba3ebc89e8f53208a051405e80ad00c2233c11b823521d6420c3688fdc9ea717747924f098c8a0004030912e9c7f229c399400188a2113c07d84ab0c8a112c05f80ad00be017402891311f5242a427584ed033214ac2ee85d7207e051446080011e664392322c0fb089602fc056805d0c8a148471f84511dd63d0429584eb0a9e177447181451e2538fe02d85211b6d38a602e805b031e06646de45a18b421e224e6c9ed0a9e2732322c5210c89209e030805d0dfe1be42a64455904e1152424c7210a99168642485a09b8702ec05681d0919312ac02881990a562324000c0d5046e0aac42a8dc30eea00040354e09817e02b46e584ec819f08d40674df3832e4aaa1f8c00d20f648ba19ac18b039103ee19a805b1e1203ec2e88e4081f73c241f8805b1ea603ec71d844d0a4238a207dc3f11e123d4c07d844d00b6148471545cb8912389207dc3350b961d2c7a98f0900b60fc470b85211c4e0fa402e8dc5017e02b4028801b001a41fc191809b1be6367c040848b1c6615f423e8dd70c92195432c80fb1c7e00cc7044fc99f9238ca83fcf0900b60fc42908e27017e006c23d8e33015a016c006809b1f93122c6cf4f058e463c127a9d0591e130cd4030805d1e12114c227854f0aba3d4c89d8fad0ba6410c0a2890111c61c3c396889f106214bc27b85a711cd3d4e03085d1227d3c261f883351e121744290913100c211448974f098a4244ca19acfc9066a3c241f8844b00b63d4a83dc68b0e953d4e2908e2b089a3d4a784cf0907e241ec7e4806100b6388c83f840d13c941fe030805b089602fc056907f09e227b42688e2ea0ff147c4ed507b8a420fc2784cfc906690fc6322844b017e02b478484511e823d0c2e884ea87df08dc48a433591da01a448a433187ba075a004c625057248ec40d843500120fc41f79255066a0cc439690758ec6227a833c44b1e493f262de8fc8a0b3016c0308e30a0a317943388600a01b1ccc4804fc99f924032823c5eb0c2540362258f2520193f467e88e02904f209c454500d80b6133c71e4fcf8bc617fa7e4c4cf1f92112c0308f2522793f26267844b017e02b42278fc909d644c27e4c521099e112c05f80ad09d63d02322c0611e6d190632286f90c813efe01592249d2f4414227910e9d033a047e481711d2d3a060bb816b1d013e9e39985e50ce2365a374c6f50dd214ba795c8c310a9372e00d800d0d1210726d3c71f1e55365605f801b1e9536466c98da71b2205b46d24d939b2636540b88dca9b2705dc0b58d929e971a0c23e4f1d8a3a1d2a4d0c55313413c2602d8db69343411c78e8f4b134204a42af8f0893433c742af89a09e973c7405d9005015a075c7a5855f1f4d3d2e02e8f6c9e3b02ec80280ad208e075c78e806100be0174806871920b23efc7a5906102523f3c82886430c8a1c043a98364a0c3017402d8dc8a0b3018402e84511f5e05148225051817602b40eb806120b24144488891d1fb2109c8225051817602b40eb80691f7e07147a589e700c2016c828505980c2016c486898d132a01a4828c4271c61411e78e855f11da133c47043718cfe0dc2784cff71295049602e805b1e11048e0928123243540ee228845321fd40d633b894ea01b018402d913f20131144720500586da1a7a7ffc68d0e95086e9508775043621527fbc71d06d23a826fdc06100be016c6fd90590472425a7f4c95513ce086448a4f099dc23c246d7805d00b636fe0a08dbe9e130174770805b1bb93b867848145028e3b82784cf0902863d827f3c68508f93f9628f874a9fc7051481a4de780ba016c6e38de7028236d27ecc915038a24327e8c2331c1d3f3e4aa81c512913efe02d8de89f6f05140a38eea9f4f26ac47081c5130d3d76199903a9dcf05140a38ee69e9727240e2898c9e57018402f86ab0c893c7634f855f06da3cac78e8f4b1eba07044764f5d80b607144d580691ea73c9471e4f4b817e02b44c388df00d213ac7a4c05b1c793c7605d80ad03ae02fc02d904f09e23d2c78e89871e92237a7a5cf4b11d93c7682785c710ae205c78e4f4b80b626ac7a4c0691bd13c7602f805b1bd2405c78e823707a61b3c7a3c3a123bd3cae05d80ad03ae233c48a890d038a413c792c0ad017e13aa78ec05f00b638167028de89e0b017c02e83bd06260d92779c05f00b638f485a82352111384e030805d00b63e5c7098145205d3bb647b88e1084e238a75bc8cf122204a44834ead846e08d48334ea78d1a082c42283249d43017c02e830b06c13a7634686189d2708d471e4e7d80c2017c73cc5eb0c8539be030805b1c2608dc86d484b9062212a734c05f00ba0edc1294e5ba3ca0f3a726c6ff0e0607ca725c1db01bf) (ReplayFast.packedGroup 6 0x1c9432351098b26253a3dfc7bf0b85441e1d1875ea1ff00044df49878002261a87dc001136543e68ed8382a1df030c09b50e78e1e1cba86ec2bd04dd1ea63d483d4a1b719dc4bc50d98a1200a286ad28b0e590d663388358a1a3100c24150cf877a1c8c3ae50cb8e3e17ac3234f539ea61b7c37086531ba215c27a9c8b1100247647a950c98e3e191a862c1a502120592860c0ef09e140361da900c830b1f140c250398bc619dc81c50bd81e20bfa859c71b0c7942c6014831b215f142c38250aba32211b2852cc3f1d9e30ea850d27707a113ce2798732a13f13cc2e446c390a6205c2e486c307a942462138628a11f07043afc75f22c1420e0ce80c6a10319dc83c507f8ffe0e0a400c7391001419e0e089cca0c3225c30050598cde344a821c1bf14c141060e0817e86b71c3c1ad503b83d20b14137500d8eb61d6438f8dd69fcf1c643ac4a038382323a4fbcd190cee34424f9c9f30cde19c44fb49f393e619dc5014033810200ca1ffc54107fd166e383859a8ecb02143b24965881a25927eec3972081127606b849c866303b41984d97898a365a7d6c39923e10fc634383f08c8b015c322434583d60d12462c1a91189029608480a48faf1a143eb49138d02244a06ec1a901b91f4e32e87d28ef30b143bc4f9788fe11f428083f50a493d4e37885709c1b02c40598269004e11f26f8ce0d1be208dc8374e0d846608d47064f49897e14f41594f2b89a61702785c38907c53c2637e838c9ddb0b441f14ecd8e6e18fc31e82cb069212fc29e82b30c2a39f60f082289cdf0edc6ed4e3b910e1b1a719c1f90cfe351a15fc2bf045d0d161a2822c9c4b07841164e238e02190a70fc5ed0d0a184a704c6c91d061cca6f9c30d071d3796072809e9baf12f4164865f0d79372e2d88d1c9b8719e4339867d1a1d365e2288dc29a43271c36348c183c6083a45dc58b109314042c147c383522ce23e0c70507ee1e462fb80288f1b0fcc45d476183d21f02296cf3509d110a621483c688c30bdc34582fe87e3097c14f43ef80fa222c05980150881090e33e85fe82371c342f18d970e5903ee33e916c81bf189406f400181f600041f7811b0896114402e80bf015a13ac7dc40fb80020fbc22580fb0236113c2eb805d0e9638247d4411b8002418207dc00120c20fbc000805d08a23ee2000c3ef01f6113c228811b2262112c7a9800101f60fbc227811b207e1d8446040fb87de0004121814102360fc408a854f0b1e149428084611a4214b422680bf015a016c00d800d08f63894244809b01f514b62e980bf0176016c00d80171c7614ac4e2847b1c6615a40b28dd688c3112c262884887e3112c05f80bb015a07442758d208487046c1f780010896090c1f88115017602b402d8017001a13fc292858d03a2059404d8d9287e311842b1424382360fbc02d82431202155c1f888e30ba214ac720424382360fbc00081150896018402f854f11c63bb4296858f0a4a1cb437d86ff114e191c3b686910d561acc47e88f90cde090a051c12f01461e4208dc7c30896000408d878d0286212602d8e3d1ea637a23c6c3ef0f1a15746f9446188c226823c6c11b0f86112c030805d0a26372c4768563201a22a442988490b8d046e3e18407000203dc2258141031637942de8e1f0ac6403429388a7025e20943c8878d08b200b408d48498b22212270fcde50b7a00040a083ef1be72684295855311c53796000814111da00040a08dcb87de112c00d800d083a153c7768d9b8e3e39f23e1c3ef08a2112c6cd80ad00b6006c006841d0a3a1d2c34680991b41087e3e1821e9b370fbc6cd845100b6367e2448e369b37112c78e80bf003600347f3841c939b387c2e448c58afa0592460c1771d9920561ea85c90f53214c40a478b9e42083a230c52b11c50fbe22580bf015a018482c89cd08c20fbc81d8dcb22150fbe000805d00c211847cb80f720b2050c01683ef0f16046a1f7c46120b2000402e80611f2e050c07b844b139a3d4c88580d707de174c886819909421ea42ec88c121b60f6c6cf874a9183018402f909f00a208dc1558f2a87df41642308061089600044e6805d1f2e050c7a9910b01ae017c84f805107de44340cc84a11182436c6cd82ab24923cac3ba48c188c24164000805d00c23e5c0a180f7089627347a9910b01ae0fbc886819909421ea41ed8d9f1e391ea602e80611f2e017c84f805104a643e415b8333118a1fa21f7c46100c2112c4e6805d1f2e3d4c885805f213e16444d084cf13de0fbc3d483a10666094c4aa47a980c2436c0d990f907b6264478583d287df41640308461089627347a9910b099e017c1f7909e88c3112c0009059139a3d4c3d48de5028623046f983d903b2174c0a1806100be0144856913d21d644fc15580d7249206642304df39bca018402f90ad227a43ac89182ab01ae08dc6f94de580c201747d74de1817602b40e74ddf85b20e6c1ea4dcb8bba13aa3d4c7a907ba112c0308f531b3e370e89784532279367e05e80ad003600346e582fd0d1a10723d4c3dd0f5207624e6c9cd00c241126cdc06100be39bc84f49cd80c200043b081771da11d8605690dc8c8b02140ef87608013229c39640018012419c322800113993486030805b1bbe37942268de0939b018402d8e3107e338ac2268e3c81f7367c2268d9880130004322806100b6)) (q (ReplayFast.packedGroup 6 0xc5e187831100510c5618a83169c174dc47055381896e13aa18bc31700514dfe25a84ea9c43438c7108237214d4df66e4852b1c614dee7c9852b21d5243e000890ea6f30b341155377899e17229bac32b06520c2c1b7537392420ca41878028a6e308e41198df6a6df0e8c1ca875ea297386c86f82372145424e268914a9c17424c7568e0a820b04140838704a6db24544aa893713cd35b66b68880876719e483c43b187620eca9b5c50d08f94da6392863ea6cf31545d7812914b531a65dc8a63025231a29b2c00112654d8e3658754a6c30fcc2224e1589be139c70a535f8bca19329aec3b507194d6e38490daa6b316ac50050918d264242967d2cf11614c4e9898288a41f483c7675357877e1ac43ab53558b5a1d6a9a9c69304e937466e89168a6a31c1c87350efa5b643ba9a7d1cb07c9493e39c924ea69b1c9438287918bea1e429a5d21100514d2638891d2a68f16443ad534583ea4cfa9a1c4ff0a4a15449a0c04d083a009c10751d38bca19c48e9533f9c7e180295cc59125714cf692a80d0a6770134292533982523d8299bc6711d914cd63488640a6671f7440753318a1217d48ff532f8cfe19c45cb532d85b21daa7fdc6ab14021b543e386d29c7f217c71f42758cfe1c2413a887b1162447c443886f0d8e09cc98b427b89a61b2213ac275110e216c4388ffb04f64c5a995c68f0e9545ae8b58732a6531a44327516ba2d63fea75cc39b24ee3ae2993c36f23554c962378358a64708647c25321a01a15b298fc43d0c81348633882dd1a423fea98ecfe7261216ea98dc74503f23fec4e38274a6332174427471d8e3a0da439b484d909a454a830c049258509fe26989cc84eb1794363827504fe418498b52a585b20e6c9524b8b971619bc33a867117194c5e2f2864e9e7f3cfc43b53158e72468c4f853138fc2218a988d2f507994c3e3498b70a02b226c2f29014a61b17a438a8693261708643155309a3be130c7f3500da01a14c2983c4bb0b7520166e8864c892720142495305809a4c0e1fb841ca32719cc8c9521d89ee4872980d2fd08d948762c9921d0fc94bfe36d91b908d94bf610e91b6a5f71c2488f52f9859a373a97bc70712f14bd63b6881287531c3c1d452f3818613aa766c5eb1d994bc634892ef8b22465a976c50922ed4bae06282c925cd4ba616e8e08a5cf03442dd875aa5cb1c7c3ab4f478d223d1a971c24109b14b7e2849110a5bb3a0c364519b873607148cd8746a5b712ec23f52d985ae1b2296bc5090e094b5616b8e08a5a70e6c83c52d186d247aa967d1d90ad949162699244911f214c44752cd8b224b2e1d08fe6a59313dc2c991c4a58f0b64363441988321852442c86511094b160f08642a39f0ed48e752bf897611f295ec5eb224d4ae63488754a56f1a2430847d58d5e1374369424fa3a245a20eec2cd0451002e0ee800b0faa093a95ac1e324b94ace2f58614a24f10f489352af8b221d62955c689208d4aa62c88754a54f1a2430c52a5838a0f52951c72124a14a162b592850ae14a862c892509afb17ac6be4425884a1cb294fd07523e54a7616b8282a5370b541e648e18002238294cc2b70666050c06a92c6a52f183c3a544678fca164c233528f88fe12ec25e9196a50b0544942528d8bd21a4c327528b80b6018405680bf09de11b2942c59122694a0e045808d07214a0627f9110a4e702cc2dd527186320c6c01451cf87220e3c04686fd239d46d606280b305f543be8da847f21de153289ad13524a149ae1da83e0a4c71cec39c8cf6a4c31cec39c8bdc8acf22ac2b3525f85ba2eea92ec2bd04d1473e1da91cf07220b243ab4bcd8e1e1c445e6525b8b76130c3ab5259818a16ea92ac38d0fa61c12928c3b50eb1493e45891d922d1492e1fa847ca4930c642f88704972b19cc5ca524789a6133c6525245899e2dd2913d2270cea19bc5cc52418ce61a045cb523f8be217ac723523d8c8618fc91cc4c1088148de1668642a46b0c4c1de838ea4670c4c1de838ca45721ec40783d4a4531a4436352279a3219ec5cb47c18e3e1f025cac6790d022e5290fc1bf129d487641e9217906a47128e0c3f50901403641a883c9a1f40348e04b8b9a1e19ec33b8b8a9a1f343c33f8b94a42b0b54810459b8b3605fa909c1291cb94846393920b8bee1c1243cc069029d21de1c9838f058e09a2416c4070a49125e43c88770f6a20b41cf8496a40b1a244e551ff8e4a1c128e3c671238d125e04b84970306101c08a8524a3f31634280804d009214928f8c6890da5133634584cc8ed71dac39651e38da6118436c4ebb8ce23aec4f851db82ca0e4a8c6d18d08fd474e0fc916ca38f19d45af51c1876a3c228d9c15f07824b342c151b18bc61c348b6519fa51a1b6a8cec72706c1466e40b92868aff15fc3825199837a4a1a8cbc7190ea91cbe38a87090e5d336e2008cdaa31b0314059918ca32719f43408b8aa31b0bdc89d517b838248028bac233079945963da881703820e741c9838d02a20e841d783d101220b4415051518d220e843ad514388120a9289dc4b1097a1b5a89bc50f02c2160a89ac6fd237544ce258847ca25f19f408d512b877a44a63918758a24f1c9431e512587f612e423e4f099e121d62890c4f722e5447e39c85e50ce244568d186009ba71ce42f286711ba544463908704a21b07040de8a8aa217) (q (ReplayFast.packedGroup 6 0x1c9c4f7836106ce257c4c842df85a207d41198dfa85a727b419786910cee1c4439688a70eda1b1436388a110e20dcc466849f05a61acc4f4848510f90b4e16982df0e221cb444f87eb1142216c33b8ec70bfe07dc0fd82330de6179c091833c87cf366c1b9c37313de017c02e800113563fdc4aa8fe90ab223b47c2812913910dce4f689e7065e1a44386872d114e1db41b9899105ba0f9a1b9c32f13ce1c344f6872d114e21ac34888a112c23fa4315889f0fd625543798339067a1bc4375883b11461c1c47683a112aa04a44e487210eb216442d889d70ada05446f9897506e619e444c432f97e627c402f87071cd2279c386872d1142227c3f58e6f12aa3fa4766832f06720c144ba83b5214d0cbe4f6869313d227c47378955017e02ec1d0875701a24b9c3ad86f913920cbc343874b0ae6198a197c9ed017a02b4030805f00ba0bec49d82d7212e3dec6b1861d0a520cbc4494ecd9cde3fa402f90b88b3f1a1c2cf4e6980be018432049f180be018432089ed13220b7405680bd05fe27c44f34bf393de4bbc4d049f180c2017c87b90eb0c4a42724b1c395079925861b38e6892bf19dc39982dd1d31257634488d7882a272a45fc39d2081129e2c884a691771a0c9cf487d8ce24d7a405c671262d1fa633889f08b47162c2d142058d1a081210dc0271da5015e02b821a8247015409147898e72235a3b1c709206912a604384a889c701543f4424d849a22fa0aec71b1d99037e312815d01bd00c6229803100d9136e01f91e888af1c247d042e985de0ba40634035806a115c1cc8ba888af00d49df839d073e2ee459f83b509b20f8c1468d44806b163c9df80350862177c2d58bd324c215745fd87070e9619b487344318b164eda1bac6410c7e17d422041278e321d541678fe6806b153c26d896312be2f4c01a84e709c22f1c09387850d5616bc5f98447084e29145e993bf227e41141ba80a51f5e05140a0937d1e6e00f601e807886eb44fc80088bb17ba11fc2b49138806b00d43488bf90cf22f4c26293c30d8a3a0c3984127806a0d8c5e984db12c6257c273812717f617442eb875b07424eec5dc873120f622ac59f881707364a6c5654035806a049e2e89196806b2fe433c836317a6136c2628a4512c225745fd87070e1e1cb445088a7113e20ec3b688310d8a1b2415784570eae1d542c885a70b5e2f7493084f70a5e14c42b6856b10f612941f6812706ea1a8443e880b10361e2421880c900690dd6418852f12c6257c8f7861d178e1d8c8b38375077e2ea222bc4c517f22fec33c836317a61c3c39688a70eda1b1444f8831114220ec38386fd0e3e2fcc22b85910b4e1d445ee926109ee14bc2b6887b0c3a05443b1838f06ea2ea222bcbf90cf213145fd836317a61c3c39688a70eda1b2416893bf08ae0f949ea8bb888af1d6c26d896312be115c27193bb06dd115e38f8bf3098a2fec1b18bd30e1e291439688a7104a2f1c213845689b7131452285ad096e136c1b18755232e27fc5e38bd30e162fec5f984270e5a229c412845788ae01a456553d78e3e1aec3ab52dda5ba1cb29ead2e915954f4e16e9178a7a304b43ad53cf94021aac3f987c70da94f367fd87f2a7970c4419353bfa77e4f0e2ae8bfaa77f4f0c2e98759277e0e845dc839d0366273a9dfd3c30ba64efc3ac53c3a7862ee42ec871f17e61c645fd93cb17f241ec59f81b323e622ac40b928715954f2e38c8bfb27862ee438f8bf30e1617640d9872d114222ac42d88171bbe2cfc3a5868d17da38e44ec855b178d4f261cd82d907a14f0e9df872117a61c645fd871f17e61bf42ec93c30b22169c5ee926109ee1c1c8f9874b114219b441d887b0ada0e640a8838f17514f0e38c8bfb0396073438f8bf30e161bf437d85d912c6257c3ad878523e622843a5866d2792375c2c0926120f24f0c1cf8ba9167e44d4148816502060ca29e4c71917f61c1c37e866d071a2ea49e3c73d278b0e6443d47858d5e1e129dfc3b517524efc385871917f64f0e1cc873d2783163c1d653bf876a2ea41cc873d12be258c0e693bb0b5a1d5435c8bf30bb2153c2ae874b17a62fec336871320f14ef61ef8f1585863c529ddc3bb0772031a9dcc1cd07c54ede2d385dea76b07042e153b38ce619e468c53b1854a0a8c174826ea75f010444553ad8cca1de43235397a72e0bea9b8c08b011e161a18ac31526e14eae1d183cca75317bc2098610a74f1c0437c835e8c6f18dc38253a5896213aa309c7270c8508162f882050c254e8e2a0821ca5af1ca496b4ee185460a94175826e9b7f0c2c6bf428384960a0a2d1c5a31a3936be7708ddd1b7e36ba9d0c4130a0614929cfc6a30cc942be39290ae9013023c404539d835e0e3a9cdc0ab016e0bda9ccc2bd04d54e4e0629392a72f0af41618664a72b0af413352f3815e4bca0d2c1a5027148660609218a72702cc17b5391861a0c9a404c3f500511a76062826687570eac34e880b101118d617882a4894f129c31a538f858e09ba9c6c40108f54e2e1b0835d035604e2976c9f926e24bb29c4c39b25354e1e165822a93f30c2c4fc53858efa391436c5383a57e161a9c0d13b08fd451e36d93810da9415637e830b062e373c1f986429d5b21bc3274e0b87e60c5a6f6ce0b1bda3ab482a410d821a1c12804d13f2012451a9b8c729215d1aa633486a904cd) (ReplayFast.packedGroup 6 0xa9e778816d1e050726748816b1cf5037e25680de82f705c47e1413182ee05c47e6412f846e3aaa07ec22f04560d3c8fb40f580421072066c1ef04cd01b67a084511e6d01ae07a806d02f614842a7842102da05dc2de855d0ba23bfc0bb81a500d6063c0c58ee880d705dc035844b0f1a05dc7a184ab1e6d01ae0d2844b0f1a01ac7758f430a563cda035c1a507420f24775802b00a603340408145039229fc3dc87b724ae48b442a806b025e04c410a80fd0e221cb47ed833881eb01b40bd844b0a42153c3c680cd1fd610840b68177079216f46d88da5034a069c6d1818b0ba236d4255852b054e36bc0e487b90f6e48b4421812f0b3a03d42b28164854f112c3c68db10ba236d42558059010216f41eb8f351b5a168415382a905560abc6d58da91b720e240f4865704dd116e0f78780884305ec225806d0b1e26fc28985211a3610843a5845b018a030c2588581000e05940118011004a4054087841d071a1a341344d1b82da05dc77f49bf8366163c036817b089612d422d83e2893b06347a8417b8a4205ea22dcf3301e213b21a6c32305390cd622d878c82f7163c3a5806d0ba2156c7f5854f02f60d3419a849d0d161a343438a7514de29cc39c935a866b19b40bb817b02da0cd44ef90790c131c443878bbc8b4b02bc06184ec893b025c514434d8aba01b40bb816d012e2ddc34381b5198629dc2a78c9b0b1e144c2e889df179604a42c08ca708e23bec0d28ee4836b12c4925406d82ee05b47f580910366163c2ef855b0a9e1574289852100da1d2c1a68a77137e06d21d8c68b012e2dda0dac1b3086216b41d881b4869b163c7f581b30ab614843a585df1e9205dc0b680911fee06a41a6868d0b490d367f581b30b1e177c7a485210a9e1574036849d02da05dc7fb81a5069a36da24ec09714710d360a28ee708a23b8a036c58f0e9606cc2c785210a26153c2ad85df1e9205dc0b68feb012201b421885af0b5a06d40b28017076106d66d781b51e9206cc77c8efd1b4a3b7494a8fef004600940859015076e1c8c1a6870521a2393c77886090bfa3bec15b861b093916962d287bb82c61dee0088fe8866b346c6998145034a34c2036c8e10b2205dc0b680cd012206cc1e485bd08620ec46d28ff7005629a40368a6b0e1e1dec27b93210f760cd21d8c5ad0b5e10c40b38165076a1694011831b071a4054045925d0761405601280110d0a10727fbcef91dfa11446d24ef5860a0e026d7cdaf034a3bd22d2c1a901161a347fb841d003600942d24ff78352022c00680110b4b05942d282e9076303cc1d883e29fdf06b409e4edd9dba05146d24daf836636ba7f5c0410ab6222a041c085010639da7f4c0250839108e07584229fc707a416282289f4339f401f84b9816246420d2c109034901e609e813b015e004403c43fb89720fec8db4f9386160d9c02483269ef70fd495f49c9895e128c2e046458d0a272210fc645043d3dae345829e9ebf162c2d385829e9b040409d4f11859a08ba769c1ab02793b361d884d925620f7a6e5c58d1b9539a62c985c29c5319dc70cc7091f461b94371911488071bfc2c1858708064afa6fdc7210eaa16c46f3c4bb08f5271e268840d0d8a271c12146a7a2761a9c331445588aa1cb26cdc36723d51eae1b38072842f179442f8875042e18021d7c30507320ebc1d187ab24a60e025f9c707073a25e24f8c04d101127be43d894f101e164496583ce93db1c2480a49e98e7a06fc1cc89cc93cf1894887478380a61e0a482d1f7045912960468089053a2412217d3910f010fb625283ed085d09ae135826703e2198a4f2cfeb1e9a14ac7f749d7a04e408c2958f5e939317b433249ab8d4a1b524c8c6a50cc921262c6884892eb0e8495749638be6167a4afc05d1bce257c78881451dd1257e0a181471ed5223633c888c92ab3e747f18e1883b712b40ed80de927705643f24915817e02f432a86bc91db0c1419c48cd889e44c23bbc415256d1bce390806100ba141c2d8854c8de3050c0a08de88c53035c06d814c85a706f47ad406f8eee01ba04cc915013227bc7fb82d3013227bc00089ab0ab227244d0859112aa23b4094861d14023fa230ec05f00ba3e122f3c70d0a531cb445187070cfa2262197c30507460ce216dc67110b621c46a38217901607d4120829e81330cbc4f3870d0f7a0cbc4f382d3015a0034438821701321a2c178849f0d221a944f485e90ce6193c120809b0541026610b832f015a017c006893b013225847f480971d55085e38380bd015a264410b82f712760e6c16a8d6f0d0221ea10bc32f13ce1c3439688ab102e229c435899105a62334030805f00ba016c02885290d221a944f485e90c5618a47f482171e0a1c8c4ba839506160d941d08753079a0f3c16d823703663904714937d09561682294c2d30d160cbc4f3870d0e561cb445588171322017c36a82d10a520dbc9b645299e0a376c4ba83a112c5127e34582f10da90f9e0948f8486e71c1428a8328865f369c16942df8e4e3a82169c9ed06e602f4056806100be017424f895505a627bc4d0871b0b22190c41389c90d3e0db4476899105fe04a416e8f9285a7127c4aa8001135627b41f389e50cee0cbc348806100b61c4439688a70eda1b1c36284c508da101c4768ec705a60b7a24fc9ed07ce27941b9832f0d22017c02e8ff70616)))) (q (q (ReplayFast.packedGroup 6 0x1c143ab8241151e04ae2f0932880cb07ac52182e3152225e45458a171b5e1c7c30d88eb11de29e438b8401145e07e416b80311526157c53683710f9620cc443823f0476019410a82130e2e1b1c36480d708a21a4425187550b2214bc29a84fb09f204ac90d43718c3625e45458daf05c62a4450b81eb14861c5c2008a2f00622a4c2af8a6d10b60dc2018c2d703f245848e988a110b600c2200c1eb148600240208daf12f22a2c384871f043e2a4c1b7916111420de441d8a810e7613dc9e28a51076a494494288bb08e22a3a10fc2e3152225e45458a17008236bc384855f14da087c52f82dd073a0de4540873b09a2220210fc36d001107ae4bc8a8b142e00246d7870911e202640f581f503f228bc1b4836706164dd4549821f14f21c3c39688a11242047c10d8029242208942808e4d1502096c39d93c514a1087e00481eb06ce0da40fa937511e2026418589fd1242047c3c841eb92f22a2c50b80091b5e0da41b38a9314be45ac1718a9105ba25e45458daf0c3638fc018c6070c021b9439688a70f9a1db411f823b0d8e1b2406b80310572128c3ba88190d41041628f832681ff0b2c8fe822903d60c9201cc2cb1b9d0026004869f15250026020871f11e202640048a8f0be61acc33281b10072290c1858705080201cc8f5804903c6041401440398082002454786b3036217cc332897915160b8c5488daf0e121c7c01c8a5f0eaa1d2c3ab8573076a2a0452889d50e764f1201cc71104821cb445087dd0fee455c528825f235628bc0fa88828013256c4bc8a8b0012290c03981f51c9100264a08a2f14a239ec4bc8a8b0bca1ce432482e3152201046d787090c36002442f87e90c0207d401c832506560c3c08a80ff14be1d2c9d880910e8e1ed40c181590b1a2a0207fc3050e220e8c39688a1113e22ac3fb88930fd6205c8ab8ef507d60cbc6da82a903be03fc16e821e80131c440044e7b92b60e64528495b92f22a2c2f28daf12b6216c22a86009b830ed41ef4941873e25e454587091b82447a22ac1f523550a0e1cb828286a71c1432391f706a5010602082e312f223c404c85050a06140427f87030dfe1c7c28a8373064e1154359868f0406082401444558e3e1d5c3aa81af24464b042dd40419b5e25e4545871f11e202644a08041152611542078417062e1c143e085e11b734d14490445592f22a2c0208a931282101c6d7845503ea0134303841d10be36fc4539161148511561718a9114da13440208a93128225e454584070e3e148419487010616290c38884551d76107c54786b30c7901064a082e3152225e438f855f14da13a426888211b7200540258041009a154c194832b0e020c2c186836d247a290c5288a17211238f452f8e7b22aa0e8c11c90e29b7325e44a0855f0e3e10741f983f907ee1c7c478809920aa48dc31e4821802620824a0c71f128217dc187870492831d2429282e312f22a2c6dc811d128136e6548855f1d2925063a4852511e2026473f897915160b8c5488a930e3e36bc4a08687151e17d43828db91d2b29b4274840d09a244c26dcc5f512f22a2c38f84390aa2101453c846f0e1e1cb4450887110fa1a443ab864706a70b2c1a9822892831d242928a8b0d1e17cc3828a2f1522025c1cf89411526157c53684e9081a13446c38eca92830c2c1868a4312822942171c8f1013236e437f85f50bee0b8c20393cd0e92149408e8e7f823e00a2171cdb90be62a3c4bc8a8b0fd2217c45382e30e662a4a171cdb90bea1bfc35587f314021c7c34f855f1cf60b8c3204e7b85960d246e74dc183f2285a6dcc7f314021aac38f8db915261a7c859863f0a7a0d2425f8dc10abe11026e0c2cb004e08a26dcc979151639ec3418a8f1b7239ec3418a8f1b8228bc355897915161c7c31e843d14f21c3c8e98a169cf7026447893cc9c9338fc8284dc191e2026434593cc9b7329b42068fa69b5f25e433e8a8a92f33924549809911e236c454887071b8219e46dc8a2f1b5e297c17c839b1ade25e26d7cdaf1b7228bc7248a93013223c46d88a911b8219e42f5871f06ce290c8b088a70eda1b1c348863f0eae3f8c1eb83b50c8a42fc528824b151d36be6dc8e49152602644788db11522370433c85eb0e3e437c17c8daf14864584453876d0d8e1a4431f8e75a2aa47ec729c30f064939262af809911e236c45488a6d09a2370433c8e491c122a4a724cdc1013223c46d88a9114da134427490f50d3e0db46dc82f89b8302644788db11522285c16b8a2f1b731a34105904682bb477c0ae91969b6b0c2c1868a4314a20e549d54315862a00a26d8c6ab0d124f3c3694daf876e277c73783e107be36b62618f149b571acc8cb4da98e4216e43ac4da583524e726d1c71f0d6618fa476c21911d934ce6998fd11be934ce6998237046a41c2699d05f0472427202cc55b08390156029805500b23702698c2331c050dc620683708f8f465c3e391de9a371c3c2c991be918b13dc7e9457f8afe0e4a45dc68704be0e441c68701021e231433441c98be622ea0bdcd1b02f60722351c6a30361346e0bb81c8937f05dc0b58e7490ab1af4261875890870b2413747b98e2a086419747b78966111a3c6d157074649ba2d0d07721be08cc851459da7761d62210c42102e205ac74a44219cfe05dc7e3434f869e394a153c2a71c910d3e786816d1df1) (q (ReplayFast.packedGroup 6 0x2db4274924520822224555886906e22cd41b48d749b1705743838b770dc21b7c8cb8591100a2dac2d38b6d09d249146c5415d8e122dbc3838b77126a24cc34882e302ba4c3c5ba522d9ba21932908c70716ee0c3438c8f3ea41b056477a4517876e145a905cf870eb147fe18592eca3cb479419c51f1876a3e1c92851ef8d0a3e528f1c73d060a224a8ebc889231321a41b846cd8d9a1d2a8b3c53f1fdd455e9dd8da90f093e9638f85ad0d721d527c3c3e107be36b43ab4f558e263d543164f71873e0e645ab4e0b80c2382a713c16302d206a42c045cb8b96389a140c0951f4902460488e651ee20a047c3513f843a110289dc2cb11293f5e0588fd6a1db123c24590eca263038404f511f8d4a39ba87bc71f0eb136166c28758a1cf30540e28bfea1c712c423d41d58342075405883c6a1b302ac05a81d4a177092c7f44dbf91321bac2ff4107820e4362297c8ed0a5e0dc2327c64f207a0dfa496c30b1b7e4d2a24cc673081a126449687e8a1731a2c1bc50b78f2e42ce1058fd2a14f0e643e28faca143082c9b9509d8206059284bce9b091640fa0cec103033a0592426c593037e2132846c21d088924e633989389fd7082c4224939881a179449c89d8908b1d247f58845065117562ea8736a117143c28691768ee71a9406843d18746455c3b983d08927133c2499376a0ef008c008820ea0cf00fc4455065a626180282fc7970c294156343825f0545410626986c493db19c44f65035a172423411a8e429c0338042df8dfe9d273a4c808908b0b7e4222749ce93206a08d480b85bf216d40d66f485bf1c813a4e74990b4a05b1a943ab502b874606f43af50278d160bc436d5003a0061852812c6eb22d910662f584189f273e4c3d55023837a480280cc1bd139d405639981490f4222a221ec43d1cf13fe60348e1a9f374c44363451786161eac1b38d9b07be0f841ae80490a2d3ace16c93c925ea1b1a752cb9909a62e2270bc593109909de13b8ebd1d4a09cc7594d299f363c9c0a18e169a4f06a498341859a4e34a40c24ff78d1613b27f5c4130836148c9b94fe98cde4a327e9c68d0c2d3f4634386629f8f047c8fc880c9e33082408f83288fb706f416c90252056192c80c42cf8cf61a4c2f487da855f0b3c78c40d981b20aba13bc277217e09f48384277850209dc8324fc185861b3c17e4f39857a3ce27d3d1f704550abe157923a9f2b17b430b4f5181e23d426d1c4b50ba216ea40ec5f31b4518ee1c7826e87db18cc31d8704826704cc40e83ec8c6f18c431b4f5d8e9e19743824dd78eaa1be4331418f831e375a7a8c2c324d13d260f7826e9e87163c29244338a5610ca79cc28b05f53cbe06b87829e4713048db4f15835604fa725c21d08850436085810c9baf12848c44db380b603a4063481f87ee36ca084c109252915de0d68138886b08cc21a8625103e483472544ad859212f432f8dd708fa11fc013857720f609a221ac62507d212b421a4e57818e1e140a984b50dad24f639c8e5682f705ec49e45398a8214e43824e659e2a09f41398e649e2b397c13b8f729caf1cec39e8c329ca339447974e559caa3ce42458e569cab123c2428e549e1b16b40a94815873a2052785c15f1be53c1e1ce90669e0741dc85182351c353c061c981a70719176e2ed91ac825f3af40978da09dff06a42ba81668847108c6994efb81ca4dfa575caeb1df53bf67b68f5d202d013e380831f063a0c3c1888405009e00a2575c1bf037a2baa77dca170382284277ccf231b6e08dc78d4ef1821e058a01ec0eb00791ea60e287a90b853bbe228844d1c55087e34189eb0d4a087c8cb86d30b2217444d04ee98ce6493a773c1c11f593a0634485eb0d561c7c740863c9dcb13fc8ff4ee3849642ea4bdc73d0e7225ea4e6c73913993b7626985c89d970e5c12582d90f193b1e45b87b302fd3ab68b091d722ad39de1258e769d471a246a24e77811e0224046808b012e3ac473b847102b225ea173c66d05ce3fe24b9c73b0e7a25ca74ac39521413a3e1b383b706bd20162388673100a15aa745c0b7016a0f1c3f94e89816e02ac230874a9d0302e401086ab06c61b4c27084409ba71c246e94e1d811e023470e4e7f8dfa1c0431e47db8506092c75687da9cf719ec7514e4da05a05147ca4e499e0e3a3c0b88fc0921324247774e3f9d123eec0b88f009c4702e405a8dcd0aba154c2dd4db587321cf40e0922a9b5f05c4745434f9d020d3a540c0b7016a01fc1e34a798dfa388a52fc0b70156478a0bac08d011605d2521c7390ce621ea4eac71f241525e678582a092b7023404780629283097c1f888f1854623be071809a91d71ce43379078910716c4944486d873e21ea40cd1b907c91f2e2698a928f6b08443154775922e01fa350c52f066d15ce33b8ec68a6b19f424c892d0c0d14be3b8886c89f749f48f944f98ce24c52212c5b702a510066d686d28717097c132820e86e31c54985421f8d061a9410f86d285c71a248f8821f8f8e1b5210ad0a31f3e0ccc87e42138bd21a4c212404186da01020f5c1a3033a44d2020c3b526123f9c02091de80cb0e2c06e925480834ef493540318e7a0e548bc400983d6290c50b800900820b8c5488daf12f22a2c384871f0c36019427f821f15260dbc388916100622284517837910e22a0439d93c514a20c341da84d904be) (ReplayFast.packedGroup 6 0x2c479e83210156016c10d811d0051021e0f08087007e12e2099c52b0265021e9e181e1063a488c01f805b010e4a0c26c911d1fc61c9c3ab4227a12e412a043cfa1007e1c9c8c880ab0812089c04349cb85aa0b745cc4087a786078423491b9063a00fc02d915b1df61c147be89ca810b021404080871d613bee8ad8524939711a43a4884713963bea18ad2d706294f0e193830b1f413b263878ec8a6431c14286c50f0a1a00a28edcbfd191e0e8c6294fb19f523ee42478e7085031bfc9904095812a0a047d88e6ca23b456c31b4fb1891e3ec2879cb2f15760b6457944b9897208aa13dc67904f520162f486931009084e3868212a1d3030c23d4fc589ce1b5a720c427069d127663081c1195d09460ef82b104a1097639e83b2832743cc29590e883234df4720418b8d0e17ec12e8664831306240c8818b032e3f120c4c49d0312064c7b1449d893a3d12819c5d109d13bc68ed85de8197050c0654387834e0e1c7784ff5815e030c278448d891a1936242864c93cf44744f390a29f0f025c7384f27835604da087cf87021e0384100832a9b5b1d5c6d68758821f3b0c7938f87272205c47fa8075021e0c9a7c3cf2720660cac0bb8ec3008a026c0709033015e3c9c19380a702d63fd245fc9df076e0d9c7c347c58f8a22fa832c39b0cfe0b540fc90649d8f0e7476353bf8dfa1c0431f53bd8cfa1a045c7532fa65e2e3c33a8d108c3713dc0ac861aa76f19e445853b18e46169c3ac53aba27e191a965c6ff0a02140c9658482a3cb47941e7539f8cee05529cec1c126db05643fa4dd58e1219dc9e346f5a6263fcc3dc411182d2059c8628111004a030c221854c8adb1c2427c43819baa1fdc41d83810dea15b23fac3a30fea4c4a7d6c70922f53bde0df8fad1dee1eba0d8c6b3036103d600780f4a6bf0e844e75353834236129a5c7010dfe04d408953298cfa311a990c1130f214c5e39e92f6a62b0bfc14e531387463bd2988cf131edb1bc47b651cd9de247340b1530f853a3dd46995307a60e2a5c3388a9ea61716c46e5872126131d640d38d84a60f19dc3378a94a5eb1dec2924a8fa4fa31e40de8a8e9407280c68446e78dce1602977c8ad1a3b14fc07c8d1ca5db141c2d888831b961c843ca80f90a9a22b43599124a5d71a9444145b78dfa1c0c7a4433f8b6e0cfa78ac10b1e2940ee38086fd0e0607bc81d88430c7d4b2e359862ea58f389c2c352c3821e05a2957c67b258d408e2f99022886712ac2194e8986da3a22747c7231d1d0a0e33a8282808305d40204d31847234c2353c6830d4d3fee7fd87f2a3cf03049574fc1851e479a77dc03f258517362e68efa9ed703c47e04d9585e23daa48acd951229264634189908c6b1a2c31a47958b1a1e52235c46b007945fe342917e884b1c8421246a38d061a8a041c08101054b0607282788437008410d44978d02125a1d9c70d0765136e02d84da9ea71cec7a946a98d061aa2770c68b1dc109d639c82748acf1c1c2b352b18e724d4a7fdcda71ff54abe1dc92eaa3b7162c8ed523f8bde48fa8d9c5b523654a761f983fd0a494a6e07082789a4f15f469351e9809247a2946c04707ea1072944c2cb045d4a16500913b0fe549ee93d8606a4fb06fc0e08a62a4eb1c246da4e958e7a3a52279c4f323e949be37a8380902b070440a48818e122202915c70905ba48aa2bdc7030df649442bd91baa4d304a480a52618d5639ba92bd2750e61054e2d98152a49f1f940b78e68847b086411e50418cf24102925c3051f1149160ac92ce9d333a64396523b8bc60dc291bc39f0cf62262916c39d27a548461ce8898a3471c242f1867d234627628fcc50123f242127dfc5a7232d393633d929c9c23393470840cb8102014c0658fbea30719c433f8b629baf16d46eb85850b02069c37d875ca19f433c6ebc7491bad433e2c28581000e1bec37f9251219e1d746aa866a8fbf16cc3f14289873e025c3ef8288a0471acc0d8866b0d0e1de27d3c72327153e568c18efb05493df62f985f704dd399610593749cc71a04436440188021b6a6fbc5dd235902460488e651cc537c610c81290679362e1af836105963e9a6b2d0131efa05146fb4d3986d201ca0aec15d16b21d0e1b683250dfa1cda0aecfe50cda28a40ae839d037a15745b687430d062dcc39c894f259a408a3a1cb75079215740e98553145206f41ce8fe50cda2aac17c82dd0e860da48104743945206f416e83d5102e2cd40ae8b691e9a04a469c87468c3f05641cc81bd07463eb430f8ef48dc314643a543518b2221220aec70916de05743428935126607a41a886e11f2a148c3a546e182ba1c245b785ed0e0e2ddc1908d8a86a324cc49a870916de05740f485ed0e0e2ddc1a88d8b0e122dbc0ae8685126624d418893a922ed0d4634288450e9507a634287030a0614148bb8f950a360ca20aec70916de1c1c5bb87430dc21b7c5b9815d06a22dac238861b02a205645a3830d237a21dc1c9921123560ca401381e915560db428c89f5090235946f889db05f1362e38c87049a6b04a469a43518b1a1c245b7835113b62dd21a8cb730e122dbc3838b770b1a140435f87191b160d445b885eb0d761a7c2ea83690aa6373c9598d75882648f230dc47124590d465b986bf1b16186c3838b771aea1e5409383509aeb2dcc35f870716ee05743a186df0b4e))) (q (ReplayFast.packedGroup 6 0x5944a881bf0252052472e85c90a3a123c21049018e6222a4429859323e9238e3c585270efe15842ad8099006202fc05d805f00ba016c4808967025216344f085bb0b26371c7ce8f83046e147c7c883dd12bd1e2e3c5855113a51e2e3c5855111c523f626291be8f17156c04c8031017e02ec056805d00b6005c006878b0aa2026c0e88165138a16ec89a81bf12e23bdc0ac8d9302863d12479cf2b257241023c5c58d0ac3158402f805b22963c0c00680190f16276c2b084151d4e02f4056805f00b60bec8a5483792920ca22b9c129012915862ad8031017602b402f805b0aa20d9c41b8d3303ea0c8c77c8915131e4a2c20385730ac207447024573920223cc47e92d70ae5245620a89db251520de018806100b6003400c83dd07ae1d2c4b0846d0a4210542898837013202fc05d806100be016c00b8e93065220342dd86fd14f21d5c48a92c6931f003400c898da0f6083a4b0c0bf015a1b44277401b817e006c343847c929b0e6492245bf80be016c2df81451c0116fe02f805d1f0616fc7c048f98e7641e241bc297041d1dfe4b080308b830c349ae41d98b2247d20ebc58d106d00c66f0805b015a02f44a681d705ee017c0ec8d3306463be401885611c09075e01881d7129a02ec3bf85c111f22634789805d00b63db24c6c32303b123e602f805b2022234e6f48235202d17062e08031038a026446988f78d1635120ebc8d30d1600c44a685c100be016c0eb86db230a236e0de8e0491a700c44a681d9017a02ec056805f00b60bfc69983231df215840e78e048ac3017402d8141028e37222acce0502ee04ba0ebc031129a170405d80ad00be016c04c81d7038a3812018c94d0b8202fc05e80ad00be016c00d800d003200c4479855908c234cc0fa820f05221a2c34388fd11f211f416e8d2121e2192c85f455991a623842ac88e30ac202644d0859306f2239a2b0c8e10ac2234e0ec836f006223cc48085c11e0a236c39e839511a6238c387852891a7154447046f38cfa4bda018c1d911c2263c2ac836f1e0a236c48086f311ce1c842e0898d0132017c02e830b06ca0e840188e6504161a3408a904711ee47cc45087ad1dcd00c60ec894d11c2263c2ac836f1e0a236c48087070de6239c39d85c1017a02b446982f705aa00c473d866d0cea23f44d588f8931f23844c7855f1201263e47185c103b2253402f805d00b61cac398836f11560c2c7828723102e236c1b2839507420f349c482d111a6082c699498d8ab623824c3c551121d25562ad890e929b243c2a885c1121e156c2af81d900be017446789111fb2249c1b78731073a0c2c4558817079e0e84391836492931c0c29249338e7622620c9c06100ba16444eb85bf03263e3a497cd4f24ed0b7e1d092e083b30b7c2ad82df0aa2076230ec3952625076634f861d1202026447187311152214c38785c1038207649da48c98bc640720ecc61d0b82018402f805d00b607647b0902f202637741ce88c921a9243606980d521a9237e1d18e108c3b0b7c05d80ad0c3a156c0eb461d85be1a7c2e0805f00ba016c70985510ab602640e28f610c3a274c094852b12ce255412987511d41187602e8099038a3d8402d8e1300be359446f861d25ae1cb44548853129a14ac8fa48df86660e743af42df8d3e170402f805d00b6000487f8de111c20e740de8d651ec20b7c4a583330ebd0b7e000805f00ba094c1d089cf0e8a0e6c49982df00e6082c4d881f5236226b2350cfe52721190e6de844f1ecd18763918ea08b8318742e080bd015a017c02d890d05fe452a30ec61d1b4e265230ec5c10c3a018402f89e68c3b18744a485c100ba017c129874f1d4118762e0805f126e24322e0c98727a6237c4c6861d1336369c4ca85bd0b8226744d0821f0b22265c4868fe7232e17a432145c191be263439888a910a6261c05f806100b6006c3508993082a11b48bf84c508fa346c2e0898f0b221e52350c90d11be263439888a110b618744cd898700c2016c719892f0d161a8423684c51a360de44c746a191be2634387861d1336261c20384651d761b4c35289968c3b4f0c350899d11be2634387872d1152214c30e8f2b0131237e2a889868d4318744c385611341190e1d0869106d2252446f812906e20864350461d930e190c4ce8559131a1afc05e80ad00c2017402d88df06d2243417f894926f604a49be82370c39209e030805f0be61acc8644643a79e265438f85910d7e018402f805d00b620743208e790c861a444c989f30bc2209c4c6870f26fa45b474c823912194f3e4c393cf27a7156c04c53cf8e1a1cb4454885311be4f260df8edca787156c4c352f98e460dba8f8c3b5250647c296bc70f0e2225328abc15908cd44f63a480cca23b164c75851138b662122881d3bb241523366cb8e3d119a44f2841c4f717ad39fe38086fd0e06190c97c8e7e8593013403340cd8cc619a416480cc9ddf0b1c2db4d979b2e3bbc718504b899e134c60e4ffd873e41e2442c8850d8d1236349848d0d893fc61e28da89f43455c9dd80d09c7f0e8c4768fdb23e5225e3f4889710f9242671f89089e6340fc7fe816b1e6139ce04590829c7f38fc0bb816b1ce50a0e3f082829d8745fc1c54eb189ee4912043c08720cd15e62bc84bb27191c9e8148ebd02da3fc225cd1132206122c7614087807e07840438fa12322) (q (ReplayFast.packedGroup 6 0x10406d85b10ac5043634189aa81b7036c05f92a3076a3f9c2b14101a4a21bec1da90f70eb63c2489a858b095a160206dc0bf076a43dc3ad8f09226a1ce439d858f0e96195c65184ad0f2902fe39e80db17fe02fc8028c1e817f04040d9873b0e7a304c0868c150862131439c8c1b0dc61cfc39688a70eda049434886a5017d0496371873d01b62ffc39d8c13021a30542d3810103661ce460d872d113e1fac6c680ad1832277c5ce84310dde220c3ad8d8f18221edc1d08d830c4a14ac1a0410d8e7a25bc39d8c130e72306c06d8bff021a049460f816f0e3e306488f8b9d0d7e040437786e30dd61cb4453889f115221ac3f5885315a608641b88339057627240c683aa82df000434186a50dc61f7c8168755077616448e588fd0dad049639e87391836087c086c73d183a1ce460d904b021a05bc60f81250eb616440dc416f9fce477c2c8869104a63caa086c73d01b62ffc1db8b9d021a164439d8c130b62304460e86ed02de3caa0dcc73d0dc646fc60f410d8e7a036c5ff83bb209616f42748c1d0e72306c39d8c131b12043460f81251106433c608884901f23504110852b1b01049634886b3183247cc7419040821b1cf406d8bff076e2e7460e873918361bac8cb8dab0d223064820888923122b4a080c73d01b62ffc0808c1f021a04947f381b9182a13a482581db07b235da129c88f2081076e39e84e9209635620dcc0010e7a036c5ff812513be2e744b7873b18261ce460d8101183e1c643ef859d1fce0734525855718223b4c0c9c1291a6d049639e873b182616c460885a7182a164408680db17fe1bb40928e6f173a412c2e2816f909e485c52541258e7a1cec60985b11822169c60a859101b62ffc39c8c1b0202307c37686e30dd61a4435987531832292c2e1884f106a21a48e28531173a04841b587b504a50436000873b0e7a304c06d8bff0e72306c0808c1f0e321f7c4b7911f0d4a1a0c9e6902d173a2b4c8cb8c1907724eec10c822f05ea352c0ff86d682031cf439c8c1b0e76304c0868125182204040b786fb0b02160c6c6822101f2360c2958d4282df1b8c39e872d114e21ac06d8bff0e72306c08089df173a1bac3aa86910d6630641b88ad2824b1c842d888831a3a1acc456410d8e7a1cec2c68c1282031cec39e8c130dc616442d387bf1829036e39e80db037a292a06dc7410e7a036c60f873f0e76304c0808c150ace205c2d3873918361b8c86a83cf07424b8460e82dd15a5040639e85bd01b61cec60980fb8ac6163497640db8e7a0f2439d8c131496036c87381d31aa60da45ce930b182204a469b91671ae6212206dc73d0e72306c39d8c130b16036c8248b4681b71cf439d8c130b4e3efc39c8c1b0d4a30747f383a10d221d0416c83cd10261db495740d98b92223c8ac40bf8d8a307205dc76f0b9102b635989fe81330e749674061831a3a6496e82bb0946036c3d3405f8b4e29b202ec5a718b1016e080813880a3043409c40318b963662000c03100020db434f8000802f17a4848400d87d2076a000c001124e233c0068115002e02643bf890722c222a43d080511d6e06fc0a440518002261a006c0170002243c2a88001119e026401880bb015a24446cd8eb7001a0744092400d8002233c49380311b36241c8b088a910a61e84487844b1186003402f805d07ba0f5c8fa81bf0b2e166476f85c9029a3d6c7b18119056e3cba01bc20b0d1a232a00dcff705f5003600b8001124e0034262803100360d9c48391611152214c0008099119e06fc2e4401b8036005e0008954801b00342ad8017001a0004018806100be00dc203805106ce241c8b088a110b6105429089190cfa44bc48e8a7924f5014600680370132000402e805b119e147420a8521065634a44c784d3124500de0068031002e112c00085511222006c1b389071d6e233c39888a910a6230c04c80bb015a017c02e805b03a247d40df81931eb6165c2cc85c924d23d946de82ab006e3cba00dc031017602b400cc1d107c9005e0008926801b243c000c01721fe000400b877f12961c1c8b088a1001a4d9400c8379134a1cec731400d82de000400b877f1296006c04c88c7017e02b407d800d137213c48b088a910a6229c3b6800100c2017402d80511e56410433c84d31dba16442578e09037216fc06c82370432206c6e284331c5d003601880ad001a026c105863481f7006c07d8031002e02b421082f1228d108600b8001135a006c3bf894b01324584453886b1142216c05f80ad137213c421089b3090e07d476788271361121e2698ef2884319dc388800100c2017c02d9337261a34c44d893351d3103ee04c8001002e1dfc4a587111e4a1a1c346868b21f626b44dc933709a607d4779401b8002005c3bf894b0e2202fc056805f00b6163c3a580191ffe1a1c00d8ff7135a43ec75d85e501f607d46998ef3053202f6242848f1dad00663368001002e1dfc4a5871100c2017c9b284211372458416b88a71d3221ac34880190d0a43ec98690cb1361006605e80ad05f6017c02d800d0032083c699442180021a2434189ad269243ea0b7c8e1002f156c04c85610f16238c3878731114222a441d8853002e1634473873b0b260ea48a98e69237e05bc2439350802f238c3c5855b01321dfc39888a910a61e842b08901013202ec056805d002e00342c6809b03a2) (ReplayFast.packedGroup 6 0x17c292841d07ea1e542d385b10ac61c640dc433b9f8e02fa0edc2850e09063605f815f800214042c685251b9a4e8420d924924e200a438281610805017e00680bf1f8e003402f855d0aa602fc2c691b30e323734280830d0e0a047402081d3017e1ce409c828514e6326413d8d3702522f1c1de8369274d017e08a800d0a0201040ed815f1ebe054402f87390e7e1d040c6405f801a16343a585a71166195402f875a82bf057c2b141db82be00340ed8794850b00041bb427ba4fa32b20edc5a70ac506e618683f6831b317c6618a73037a166a0afc00d017e3f1c030c0011b96057c2c685b1226e1e543908dcd0a020c349a68cdf115a00a43d281ef2465017e05f83c1077a0034020830d00c2017c0c68c630e3206e428381db110602947ae839283734d9c09e8d42831b010402f80bf077a2ebc03083a10dde1b8c572872d113e1fac19c82110432207462e405f80be02fc1de80410e560dbc6bd41218d0a0de202fc061017e0efc1de804100be1be438f87190e9e08bc65f8bcb198a2c0c2cf821905ba0be46b1405f80c202fc1de83a10dde1b8c3a0805f1796331458182dd079a20443f783390422086440e8cbe80bf018405f830d001a017c09085f302df14043824121960202fc1de8bc900c20e8437786e3197a086419c87ef10224e240c68b7480bf003403080bf077a0e8437786e30e82048451f8a1305ba0f3440888130fde1db419c827b0432017c0568a708243003405f830d077a0e8439f874102de0b741e6881110261fbc3b681b902422f049148fbe82430e8400686ef0dc60ce419d8f89043204840ed8c93192e169c6d541db8a0e16c4441854d0e0a1ad41ff41b98e820e8416e83cd10261db413d418d801a1a1c1bc416f8002003405f8175061a05bc16882d915560fc43ec820904060584918932082df02fc1de8ac107421bbc3a083cd1022204c3f7876d1f1209ec57a855715f1018605f83bd0742003402087390dde1d0462f8bc7198201844418c9915fe0b741e688110fde3e2453940db8b4e1d52030c7391982010462f83a10d221ce439f874115fe0b747cd400d8e761ce46518061194a1a0c06d800d193a010462b818d1022213c0b782d10dae13140dc83a10796239497041b9831a204439d800d193a010462b874103820f3a0c6c0010e761ce46518061194a1a0c06d89a9017e1bbc37188a30fde1cb465391df279a0e841de8af7194247845df416f8e761ce46518061194a1a0c06d800d0082315c05f8741079a0e8408dd02d0ee64b8437e86f9071e349c33140618e76010462b80db00c2465c08d873b0e72328c0b780be82371cec06d806123be0e8435f800d193a010462b873f0e820f34409876d248e1b22030c73b194e1b8c39688ab102e1cec0208c57134e268c39e873f0e82046c6508af705ba0f341ea8d6f00c20cb410c82bf1acd046e35f80db0e76010462b8739194602fc4b18b6b05b20be46b740db8e76010462b8739194602fc34886b30d4a3284652811b194e036c1de81da82371cec39c811b1945036e06d873b0e72328c3528ca50d6e003464e804118ae02fc0dc818d015e068c0d4828504be2dac17e82d90382353a142c391017d06e639d8739194602fc32e84d8831b003498e80db0e9a1cec39c8ca30d4a32943598ca10d22010462b80bf0dc61bac0dc825f16d64abc44488690c5608440c691110a920d940ed418d8e76063405f41b98e761ce465186a5194a1acc65086910082315c05f838d031b0c4c0ed40db8e761ce465186a5194a1a447f380db194d003639d87391946063438c8ca7001a046e34886a501b63292006c18d0dfa1cec39c8ca3017e00341df82630719003639d8739194602fc0c686f90b3e2dac0208c570e32329c391871f19421c8437e86e30e7e1d041b5844703720d0416c80db0e5a22843ee82850d0a0e3464f809d023638a40fc8d83001a359a142c73f0e821994120809705090d06000836b0e7626a40dc875b0b5e031c0c6871f0e72328c05f86f90b3e2dac6508723177e329434189911f8a02740718af70432025c69541b980020dac39d8739194602fc0c686f90b3e2dac0208c570e32329c4d486e30e820e841e08341018e3294273868303721b5a1b5c73b0e72328c05f818d0df2167c5b5804118ae1c6465380b30b5a1d6c1d08341194a0bdc35343418dc61d04996418d8e761ce465180bf068206342d687e286830efc155c6b70ead063639d818d0aba329a0edcbbf15ee1cfc37582dd110a0dc20c6c0010e76010462b8739194626a405f86e30e82063465286a50d0640b41d083c1018e3f140dcc2d10ed5063639d804118ae1ce465180bf0dc61d0439688ab102e036c34887550eae0e841e6816f85b22dac343825f0b3e199c092c5f91bcd036e371873b0082315c39f8e9905ba2bda020c001017e1ce4371873f0e760ed494180db024a169c2d785ad19460104653816f0eae40b434886b7194a031c74c81cd1dd905be06d81250b4e1cec05f86fd0e461c7c9ae8bbf1942027457b82191acd049639d81250082329c39c8ca3193a036c2c880bf0dc605bc37e86f90e421d348dd8d270cc646fc341924682df1cec0928041194e1ce46518c9d01b6164405f83b50dc61cfc3ab902d0d22329474c872d05a222a41f188530366170a020c001008202fa092c001017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0431b851525960cb414083570c6e144c7d8911b1e52443c099911681531d6c0d0842880ef128400385d303323f5c8c5854f01b206cc34880a900ee0a04117872309c61d62054c4a1000e174c0cc8fd72316153c2c780d90a561d6437d87230a4a20840548231050114ae34884a1000e06cc271c3a109c506667eb81990b1e06cc1d081a108521a4427180ad2655138e37680d9001a25c44b38c6307663172250c55d03a5001e003858f03a5001e00381d2869b1c7c359875c850300348a58ad316062bd41cc9350800f0a042a785d3000e1d6487b875b0e463c3c88d90fd221e14ac7cf819f0279001e2ee8281000e148426383439d8a446424791048503074c7eb858f0ba60a0487b875b0e961a1c35e82a98166030c0e7428183a60a0428a84c70ba6163c7eb81a10852073c3a780ed20923d241a6428183a6174c2c7800703334be43ac4007800e074a040cf490541001e0d081cf01620f1c07680e701de038406480b30156174c00387230eaa153c19690df1d8a446c88c8e1b1e52020424484a1222e3e5c32d865f00a2430c7cf82a9033203dc0a184e2800f0f1c39187550a9e0d0c1a58349227e1d2c3438f970d7a001c3098f19050124561ed8914897312e44e28489090a3afa4e2d101091e3b02018c0311f9212142478d9c93731af43ad49b58b5e1d624d9c7210ac526c65b48a2916d62db490e8b34935b26b451f49ab93562db24d6c00d13362f024d5cb3516d2268451449a798c2255c62c49a587464c4c7f9924a93474c6476e499d982e316c654899d1786325453789a18746071472d924a933b305c1ca8c5a9337071413f4997a2e2481c3ae42c9863a0b224cac04d0839264e60b8c1f22d6306a4c7c05106c9261e37f8703275514ae9b3852b18220e8c5de4133833203dc099497198c2273c6624967939e3acc5bb496381861af24aac5af12aa4ee43c2495585ea25524b0c165213a41dc40648e1884a23824afcca9192a0ea464f495590fe1e149aa4951876a496c928494b8af6343c2c0431b8b5e03740b2831b24a904062d38100813f038c04f49498bc6025c832492d8e324d5c35289eb0b3e40b48cb83c10b7602cc9c988c68edf32a464a8c9f073a07043b78e688003000477d4927800239ca491c00122051436000850c85030004140491d800247c218ac0010629246600091e8922b00046d641e9800207a2488c001241510060008400921f0004850490d80023faa483c00120bd23f6000908a91cf000485b41078002041a3c8c0010f212396000934c908b000442248e3800224b2470c0011f41207e000881e919f00044f848cb80023d42157c001055d231e0008e568f2f00043cb404f8002013a461c001216122fe0008db08f8f00043e342e380020b8a174c00105d122f600093ba915b0004766478580021e12404c0011011225e00091fe862f000418b488f80023852442c00126e5220e000934e8f8300043e044118002104210dc00104351e1e000878685c3000417041ff800207fa43fc0012395218e0009176818f00040634029800200a241ac00122b5209e00091628fbf1a9412f87de903728048958bc48b3f1a942cf825f0e021be48a783931a4e1d52409c86706e11f8e4628ca68fbf04943aa47dd861a1c641de88bc8f6b4e44406829124660dba3d3c1c11bbd1e9618683c11b4a3f9a3c5c2dd0f070e740de83d48eff17e496f4545801a1c443af907907421a9c2a286ee8ee30dbc9c8476b83820d6e734835b109d1bbe338867719811bb61ce839f16b11a9e33f867716e91a8e38792d28c0b07044f745cb997641ec7198b728b8b07d497d450f834e058c28791cc8b0b169c7af936b0b0916fe163902c8b3b1a9497087550df61be439185831aaa26422cdc72125dd017e35285a701b6017c97086fb0e4626446aa8f5e8b3307e472645978bc61c4c907456186963b4a2abc0070b09152633b8390837326bc13d81b88a670c2c89f44af8bc612ba14ac5e3060a1c5410c8d4925e20a5228bc0011d164f32278ccab273a2f12257c3050e2a38b498944ab83c62642243c6fd0e020c3c81687811321112e458925302b228043f98591074249bc04c426f84de210c1638756886722642c888a3140247cc62e44218cfe19c45b943f18be64eb2141c28320a10f2e182800d0bca092c7ee83830d221fe41b1887f0e2e31521d5cbbf074645ea0afc71102bd0e9e3918516874b0b7457d4391801a4bda1bbc2dd16050a0e141886284d70b1c135819308b504968a7812513210cee3f986ab0e3e17cc19d86a286d70c14388887e868311c444b433ba30e064c1a9427b80021c8c45f41b9a2c22f0a0c1c0970305064e37d938d0af21f8a0c6d18706a5057e006907882330e641d940d98cf219f465b40bf8382036202fc58b0b4e1bfc37c85810cb6036a020c6570eb50036006833b001a017c05f87390372064c0208cc30e32057a020c1930e7229cc0208c5f136a003402f86ef0dda1b8c39f87410ace1cb43d18771113e063441887230e421c7c5e38c99197604a47c483a7037a0524298833d0a6605341d2811909560864486878283271ce465a873914e60034280858d00be14942038041017e1b8c39f86eb101a07d4302885f114e1cb4661855d0aa64b448d9827b19322f1c09e81d3032506e6006858d0c4e02fc00685010b1a) (ReplayFast.packedGroup 6 0x2284454885b105220ec43888930f4241447e7849522d22314329887d060e0c240fe840b0c52128c0ca824524350846384800d037a21ec90088a107421cc48f987f3192d017e1e584a1183e04ac2a78c9b16ee1bb4003821100be14047af85a704d628045e587230a1d084660f812b0a9e326c5bb86ed194e13dc10884f9198508462a78c9b194e13dc60f8c630e12001c006821106761c8c65f84af1795143e28787588943153c37683cb0cfa128400344f99ba2091a261d07f0ded1286384800d10f6228439891f318aa304464b844b0e3e1aac06d8c90847708ec5b443cb8a9e003462d8cb9192a0e7438793c0874b163c311433198b632e46548c17038a441a135c9a50e120c142de8c5f0bca0f2c1258fdd09ee0e0c3488c570ff201743f7875b0742492a11dc00d26a22dda108c6a50d06017c8168755034709ac09240d9801a316c65c8c950d462dba003c007200a03620c5c159243905f64d7827b178503e610c8fdf01f23e12095c15102b2166c65340d982fa04ac06c8cc482fb04ac0be40d99376001c006827b01b23f545e4417d94ea3314003839f07322dd460e848d076a32bc27983a5094104ae0be818b14ee04ac0d18c1e8257062c06c812b0e1200340be87470fc2001c2e08241160608442cc8b768423170412083b5001a097c2508cc30e3e25f44f641a381b2003409587091136217c3a387cf03462ddc58181f905ae38cc97d823b197e330c108881c842704a47cf41a381b204ac384800d11621fac9298007138609ec5e583310742226c3b68b03042632fc38f90f727ae1d5c34884c30d661b1c66182d125f627b41f181f50482068c170829c8663492c77a8c9b02a205646e58ca684270c1443287eb0bc61c54476821906e20e8419e86910252034464d418b825615240bec399073e001c0c58c1f138629dc5bb83b5061a170413d848d1be63c6412b825b16063f8c5e58cb1014a222c41a84a1037e1c7c87b82151dfa1c146d291af06620b843c8812f023a05f477c418b82560e7c06c800703160ed4941830d0b8237cc109871f21ee1d5c06e80650e0a3c642f08db90f21084e00383b5250609ec6f980a50b8204ac06c809d04261c4439688a710d612845148aab16e208642f1862b1f0a1a4409480d116d112862e083b504ae097c24689b3093b21543ab448d876a37cc2e0858f0e960404146829107c60674406421384822f1459a821304be2f1a0c5c399073e03640038a4b168e25bc13d8b9d0e221cb445088a71152216c43588530316123460a81bf20961722246c71f000e25bc13d8b9d149604ac2c7854f0e96304434381291836264c3f481f5080e248441b813b023e3e7c3c8831f06e5062e003896f04f62e740958c190bc62b4c986821906e2306c348818b0d0e08b43a5858f09d2305426990b4875b2164437880a825732e465b8707135e001c00680d9037222844518871278e48dc60b8b6f076a0c342e08f190482097c12d8cb5106a3fa4659871f0eae04ac38243a58b2243da1c8c4ff11c90dde0ac84f71dd1001e003837718b60e4452d855d18b206fc2508c5918c213a4269904e8723318463187331152214c52d8391279231621c8cc630e6619dc006854f18aa1c3c83c858f114e1db4450887110b619dc4c586ed0e961a1c3da830d18be145408f811d0bca1fa4246853318b90dde0038377072219f42ae8709001a0e741d2849d13de32ba1d2c39d001a0e9453681bd0cee0e74384800d10f6480440783a11bbe477c7f38b6d0d2222ec65692e313d90e461ce8377000e0eb427c8cc5093a0e4435386ef04be48cc2a28bc8872333141ce839089f319dc1ce8709001a436c53b899b19610eb61ce800d0b1e13e46628651075913e627c83768c2706f46ef44f98cee153c2c7839d0e12003486d88b710f622c453b8c9b1082203c443886f037a377c1e78b7707421d2c3438cc30bca184c87b8cbf091a13e2309c5910b4e1f8a299c71f0f221c121bbc00706ee128406c855d195229bc0de8553192a0e7400689ef1aa21e941b4813d1a6a2f0a1bbc377073a184a1bbccb9073a00342a78c950e1e036483c400786ee1a7c003452b977a164c5df43a583820e92271ca6d19262f040de9338874b19dc3848763259a4802003c133001a14cc0998377000e196c53b81bd206d0dde2718369074a04cc00686130e1214ac1bb8c6121b6318a1bbc6130e12196c6628cb10cee0ddc6da465b81b20e42309c00d197232dc62d8ca90e66070445488ab0d864bda1d2c4e3026600341d2853398b631849ad8c62874b153c09983a50a5619f4384854f0e4614ca2cdc5011ebd14ce00692f710f629dc64d880f037a0f3c1d087590b22169c65384f7129914ae384800d183a436c60f43a5997232dc64a8a6f0e1e06f41d290d489c70dbc2ae8553133a1c2406c8133001a138c2c8852b0a66166c1d18c1d12ae3052271c00d232e3f9c34883a10b36138c630459b801a21ec40783cf22f2127416e8aea8a6726b45e4452b801a269a271cc5909a64132214cf97258d0d5e0d79259078d0a0629288370a0a140c1048203005108c62d8859a83330b643934133873a0e645ff40a98bbe16946c24007800e074a03bce7f064d001e2508007226203642a785d30bba3f5c154918b033202a403b871f21ee02b40d09171039e0f1c073830b0a66)) (q (ReplayFast.packedGroup 6 0x1afc2f180df19864e04238887d0ca63fb42b782b50d36165417240df85e21a2c35284cd0eaa25647ca405f80c2307c65c89c300ba001c2c7819520f62f2c5bb830502560e5c2a78c9b0b1e22cc661824b00de0e0c65387fb0b4e21d402f40618372001c02e80df037608441da87f303b2170411d82431f8e230440680610ac5090e6508b6b15ee07e48d8423b80ba001c0dd83a701be08441da8df302a20764006856512c236a43048ffd136106e602e80df03760764383800d16de21b445081b88423163c08088b3239e08443b48165213a4bd2108c3b50b5e07ac3ad86cd07c507f6238812904323dfa0ddc00700ba037c08bc68b1a8a0ed4310907b235e176c81340df822e19f402e800701be0e9c0bece6f0d620edc4ef868b122e18840ff840082bf41ec178868b0375037e003817d01be0e640af81fc824b1a9439084ff0ee61d5422d812483fb1c1c0068bc1147e06fc9e2894f114216448f98a01178906ee38f86ab14021fcc0fe84cd077213d42e6808082fb01744b7827b173a037c60a871100ba001c0068a4b037e458483c88a9073e214c5a385c90d160bc426286da81bf045c0be80de832b39bc4ef83b712a905f6003805d0b1e41ec1cc854f074e22cc0be8195042208ec64881bb193108ee182858f20f60e9c45981950a9e1824121824b04760c14535824519421fcc1d08f891fe60dfa122c72d1142216c7198af68487153c2c7907b074e18244598ca30b4e280439688a110b6172c57f423b8a02169c7af879502a211bc1c1903d06b108462c78bc7177e06ee12585010b4e3d7c3ca815108de125c1ac41958a9e18245b58b73166a14042d38f5f0f2a0544237872d11421fdc4388ef522a221f20bed07b074e18241cc817d032a06ec64c8159048e13e423884f5092d06ee1828707001a13dc0ac81fd0376179412584c283771c1c0068cbb0bc64a7a0cacbbd178e063e0ac84f709f105f6383800d16d22dcc59a815909ee45a42f2836b1079037e02e8117000e163c83d8b47073e153c608870f12d625b435f83a71166292c5ce8c1b0252025c2f2817d182614042d38f5f14021e540a88c1908de125c1ac887d0e5a092412286911142227c3ad885b0f5a20a43f58831074238cc1218181092a0cdc7c4840b0376063c06f86e882fb04a4387896b12da003427b8471032a30645008591201a15aa08bcc17022e0e94654866d0e8a01740be837914de327c8b08159114222a40df87ad10a617242488180822f305c02e88ff02f901be23884f702b243e42b8405d80de017453b406f80de017452d406f80de045c0ecc67d000e19b41bc8d450d0219cc5b78cb50b3e1c843ef41178422017408b86ed0e0e001c0068a2903b229b208bc0070d160de4383800714da29ac1ce89331146045a108c211000e01742c788b314e6153c534870f20f628a48e98a128423017453741fd940216444a640d782b20ea2037c06f000e04cc383805d001a296c5378a4b14da035c514867f03b321b445081178e0e00348bd91f307421fcc53840d794b61c1c006868b06f229ac33e93c5089622848f98a7080df001c2c7907b09410176003805d00de035c65c8c63196206f4384800d061a076439084ff2222178408b8b770cfe3ae41d0933c822f0e74384800d0d160de465387df0cfa045c66141d9996206f4384800d03fa326c658868b0b3e0de46618ca701b311c470b40d780de017400380d718b631640df85630cfa0364383800d129e41e42c8870d0e22206a06cc4ff061a44442f087450dda41ec28f93451019035e02e8007037a0e7406b839d037a01bc383805d000e0034654821116de036439081d9196a19d49008975129d036664a80d906b619b41bc8c9e84230e741868707000e00343458379193e0d6c64a872109fe44440ec85e1196a19cc08bc4710e8e2004120916480df01740378cb118c632e4384800d022e07f65bb867f23362c0a08bc05d00de32c465c8709183e318c0998007001a41ec2c68ca702b219f43e288b1022a476492987e52626326c5e581170616330c2e2832883b34d7c81640d781ae1c8433e8707001a21ec90088a1074247cc3f98759195616444a7406f80de1c1c099805d000e00340ec8c59037e19f4219894e83b3001c03787070266017400681bd01ae1c8433e88b710f6480442988a1074247cc3f9875903b232aa08bc4250e421a944f587730eaa06bc3c3810c81af19f4108406f826601740e98c5b195206f41988bc300de2dbc06b82d515f5035e00390d50f521c342c88a01196501be60b800720f6163464f815912be3fc40b38fcc80bf4c943ca405d8796153c2c7800720f61bb402f8d45116619f402e89c1137a318c5bb8c9b0762330c0de85e503fa14047af85a71f8e05440d28a0122561e540508181197e2f2c23782210f5e1ec4094849710ba1e744158e6b0ca638cc0a68149092a10b4124802d01ae045c03741fd9986326c65384f708e208ec0a8923503fa04a45e5423b907215c20fec30d1be621dc7698027090239b48988f6880bb153c2c7907b0dda19f411d88b30b7a084404b81fd0a0201747af8fc722560694050936706de399a0fec6ed0cfa08ec0fe8723077a44ac91a831b1bb507f662f8c5708e231544c28989001a2ebc9b3819518ba28047f7836f25b63e620cac4f708e2179438787090e5a) (q (ReplayFast.packedGroup 6 0x190620a92a6835b1c0c37e8dcf277d06ae37f87010df2044c0d681ab0eb118ae3868bea8c53333c0948a8c8c4716cc3ad4609a4d637040f592ac86370c6c1cd839516a1181604b8ab6854f0a9c4df8daf1f79137639e873915bd0cc626e83308c0341e42ccc70d0b31176e380830f0622173620892b68a1f0e7428745cb873e0e645a845c5873a0e7c5b045bd870e069c59c83268757105c20783168397072c1d5449b861a46ac24d838c8347460c8e38c7e81ff086c36c83d710fe03fc0d145a9a58a209a2cfc43b0b7510f6392843c8b37070494345998e1e1c445e844a18b1612821bac375053d128637c84a08b2b03141144571841a081c30780008ad71a043398b728a93169c2a44565924a2ae22a4c3870eb11516209830f026514ae07282a08a2f0394100450f873e2d7a284c509072a0e6c5aa450996ca0e5c60644f98a16218a278c73d0e72313a271c39f073a2aa202ec30500b913761ca839b169d130e346820b0c31130600084af8b1e158a1bfc60d06fd128e39e873916a5128637f85a70dce036a24bc64500c61ad423d41258e460ef49198f750249125617493b8892317ac6ba446595a2056457442cd8e461274166875688b71cf439c8c0a88973bfc08942cd859a0d92219c3c30d62376a216ca9f0cea28da210c1032379100605880c509dd0f2e79d91dd09dd0ec6099890e875716a42ef43a5826614921c0c1bd03822a321bfc5130e090dd610082a086d7419c9d7861886af218c2f7889686771c8c1e289b486632d7c1cb8c0686372d841cb8c0886270e741cc839f16890c1e0138015041d037e39e80de85cb13fc2a642d3909212ec14442af88ca149214ac1d70f762122144c5010b1a4b1c081858684d720d43824249878a0f0c10d42458dc21c12121c5150e0908ee1ce8a428437137427280c6842f14842364211802a086a0ecc1a51be50726410881e8267047c09941bb8e92175c36941b98e921b520d1c6ad087619020cac10302d10616340828882bb0ba41f14133823a00a2092c313071e06941b2411b89820aba084c73922f5037e39c8c4480df142447240618ce2085a02ec24b00dd001e003900500b9017e0f7826c800f017402f800722560ef43ee81091be5001e003805f00ba01842ae858d20f61bb46e685010e324d5c1868fc723f2373c0ec88b30e0a0ca479f81d3014224842a981151e9a05740a8879102361c2406f8ae518b24d9c52d81f9037e3d6206fc00d0f8a037a08dcc5b1952045e0e080fb812e0612030c05d0aa6018402f805d0e32001c18687a50236258407d91bd1e7e145440640fb8d0624b2030c05d0aa6017402f87a500ba1c64003805f26ae1a2c088822f20f61f7c94781d90b1e04f498e83a100c21c2407d8c5718ba2b945d78c5f26ce08642388f7e81f7074c006839d22f6037e6558af919262f04536821902520b4a030c76f18b5017e02e871d024a017c02e8719000e01842808153022e4c2c8fc813d01f6241406f8c5d15ca2ebc9b38b59043207e47b740df800e017438c806102a64c2c06f80fb8e321aac942837481bf001c02e87190236018408b80df024a19f4985813d02a616342808709026600340e991cd0b0e100c7cb8705063e181427140df9b0a1a94341902d078e02c4160809da6fe1b5a030c05d0236049402f80070266065407d8061013a315c06f8bae81f7154c02e409d826606543848061013a068c21080fb1b6a0b544d540fb9956327407d8bc083471c64352902d06ae465a0cac709001a2ffc5ce8ad3168e19fc0fc82d50e8e45e43e783a1229a1fcc60c417d8d4a1a0c0d1902c813b2bdc0ac809c824b017c003813300ba316c60b8b6f15f6049438e8bc2824b0b541d183cd0f1a2044120824b0fde32d43dc81c91965046e2ae805c80c328041ab87f280bf001c02e805f2172018208bc5b51fce069c42441119402388c7fd40df82b2044407d809c80c323dc345813320f6018406f851f25a1037e3848133001a145c33e80df18ae0eac64e40df8cfa04442a981590e12027407d80de822313c462e40fb82b21c2400686f5052a13dc62a40df801a2f042958eb117790276384800d15ca2b0457a8afd09ee12ba030c709001a2ffc4b78c1315a630547fd81c10cfa306449985e310ba21a430081f500c234e45ce406186e23d1c900405f80c232d462d800700be32a40e0805d0d1626bc7fd8c170e3241ec1bc8c9f251e056423881d31c2e3f2c64a8eff02210186003805d0d161a948cb85910e3240b41d08c5b0266017c65481c1182e0de464f81590701017e47b800680bb017c02e80df000e0ed410880e1239e01845bb809719621fcc65f83a70b8229dc0528bcb013a2c0c0df82191dfa44c475540e18d4a1a0c08d40df800e017408b805e8103164c27b8d4880bf01840408b77012e017c6588c1f072e32e402e8007074e29dc07d8bcb037e329c0ac921d0302326c3d8812510ea091c661408180c2017c6588c1f19721c244e1805d000e003485c868b05e205f46538bcb0cfa037c310812b02be326c39088e109fe02c4070808082bf0e6488e412b8c421a943b992e10f1e133206fc00d0e12307c653867d025632fc1cc815907420eec77a81670ff21fec3fe885d10ea210406f412b8676057a06fc9c3194e1f9464d88e101921c8433e82f10d1609c44de89c10792) (ReplayFast.packedGroup 6 0x536395836f235607d403c809b04162a544058a63073a05e498392f681371c4439688ab102e01e404d814d11ee0e8c10a83d323322d4a10ac14d11ee0e84395836f235623b46f980a504290ec602488c0829b1c443968079029a116c04d88a116c6068e3838e62829b01e4577809b0f5e1c4439688a116c61eb4395836f061a46ac9c891bd022a0544052814d03463a8c2a782f9191631a416b8f8a83472a3c0bf414d80f2026c3d7872b06de46ac0fa8c7f0346386204dc7110e5a22ac40b80790e560dbc0a6809b07a60fac49683b111590fae413878b189d0f4e4138ade87631cac1b78079029a0e743458d45151e074c6a986f282f30dbc350409b8e560dbc03c814d272204548d5820b03ea23b40a581790136156c00390671ff1026e58f809b10162fca0bcc7110e5a22ac40b88a90f422a3c0e983b1202a053c809823706660f4a0a6c0790e560dbc0a6845b0f52266439586f3124a31fa0a6c0790e221cb4450872b06de46ac1058c7f0412080c0fa9391061a266442d811d0296322c767826b1909052e3458fe481372c7c33b8b2a80f3052c03c809b0f8a1ce4599867525ed026e04d814b873a19cc39c92f6813701e4395836f0e0e1ccc450885b013646ac3e08a42813707d41059051176901e639c809b029601e40a68455085a2fca0a6c7110e5a228c39c870714ca48dc513414b87d6052c337873917e5052e1f5809b00f21c4439688a90f42228445187390e560dbc38384e10ab6155491b871116b2153c0348b5b0252052c0a6817911d515562718a4289c30be4388872d1142074c27090df206e0b5c0df8b5c87d7026c03c915d121908ee2f58ee480f301e4395836f0e5624b2091c2d721bd01e61f58123047601e222ac66f17e50fae1f587110e5a228442d905103ea1cac1b7870723561eec52143eb82461c4439688a110b641440fa854f0b6e1cac1b791ab0f624dd40948f4d1f3d01e65308aed0e560dbc2a78c670ab604a40038f9f00d201e470d412381361c4439688a110b6228c39c872b06de1c1c091930724221ce4530907920a211543dd41238e560dbc04d81d3024622ec395836f0e221cb4450885b20a207d48d58671076222ac40b87390f16457c7ea412381361c4439688a910a6048c6408c7507fe3b720e1c2a321ba0a92091c72b06de026c1d887110e5a1ce433888a110b641440fa91ab0aaa07ec0fb887108921fa42f281230ce21ce4383887a824707d48d587110e5a22a442987a1114e1db445087390e561c1c3da9375064a0454181889307d641042698edd0d2e1a5436481c3024608e40a54555a2be4bda1d8c1d315d640da04dc09b04771c4439683b11141026e395836f013608ec4968ea30e221ce44a087110e5a22a442987390aaa19d41cf92f68aab2d745ac81bf26ed138639c87070c322aa211dc7110e5a2284383823b0e560dbc04d892d0d1224cc27092650aaa467c90c939b27260bdc43691d51b66038c81b8e1b1d8a051404b8a269267026c395836f125a074c81b893315d525063e78a270cea41e2499c64112ba083471280a1126e3b1404b8b60925b25dc492c20b1cca245e75385450649243e2098316918b0c146f8409b81362314287890d8e7219cc7ea48f7873a4062462c09b0e221cac39688a106de1c1c46286a18d161a82476d1fd1fc61362473c58b20f523163538a428137026c388872d1142216c828872b06de07d48d587110e5a228418985b78e0e290a04dc7110e560dbc39688a110b641440fa9375064a46ac1878ee10086026c34580b105e616dc14f48bb87fe40da456ca95104e311244bc1c526dd18ee8e49110807b00f42278e1a821704ec09e8d731da6042c01180c10c7521b63ef8f9e8c3319d443643b18e0e08ea102c9770d1a4ea4102861908360ec243acbef17d62fb400b8bce87ff44348218c74867f0cfc1ff41cb8b16072a42ac39513411bd61ca86f4907b1c3471f480b8dc6202a2a4c6fd0a9120e633b8fce867f1c8419f482d9d0222fa415c30b1d1d0e161c28eee86ab0d5478a406587120192414c73d214d14be38a852e80a7014c912404f8e06013a413c3952055207e0ba88ac885f078c217481b8e7227b21e8c39507a1202e39f902490031a1c4a047fd8cfa271a3fdc70d0c5907a64ad81e88ff325dc48647e392ee239a00bc713002d1f86882910f089a44623efcf4d279604ea3eec39f07322d4a3d8c39d0f611eee1ce87ba8f9f0e7c51347c5873e2cca3e0c39917351eee1cc8a488f6b0e6460247b1873230023d7c39d073e2d8a3d4c39d0732302a3b7c7250e021dbc18b42d3851211f40618b3905a5152638185491ebd1e3e49e92f684d71c7c135478d9e324c0a28dc417081e24841d588850a361f0235cc6b912451e1e28d870489e313c483c426b8f2209aa3b7c43f0c8d1d8e0fa8323105a181a398c4f723c51c7628085a726123d7a37bc71f09b237cc87b80650ead1bbe1e08da521ed1ba69a987588dcf06fc13f46e18946025c69746c38e0e226483c885d0dca1c3c38885ff179d1b0639988a110b6228c38392f71b7e037a358c399073e2a9a356c399073e2d3a353c399073a301a21ec399073e2d520eec43d03ba4af21fec02707fa209a20cc20d08311a8e06e87048d374f441f1465f8e3e4a8232dc1c11db90d8e01786c106c51946387871117a9)))) (q (q (ReplayFast.packedGroup 6 0x19be3688f348b5f01248d08705123217bc10742b9936e25bc49a8e7713510ade15882b9056e431a2b4c7dd0f1d12d6485839f14490fae05880c103a104b62e8812d0ea90ab64668006836b1bf435c93be835b08748d4913e810b0014016c5dd07c900ae016802b1cb1012e025804d0655006e80285630b1e006c1b384b1010a06d41f58921106e04ec2b48071055a24840ad858f106e047c3c881ac855b1edc14d82ad261e12dc25a85a987ae1d6a2b4c1b502b624842c78837023e241c99542ad888e0a6c2ee85d1055a109e211928907c50fae0ad858f0e960c8c29285030a0a0a04431868e82b70d9c0ba815a85d31bfc37d85a8836b4b040da82e90826106c19ac5210cbd0ba61b3892102760cd42c784b10e961a3c1748e7f0e3e1e32174c29b261e1744156c3d727a10a6e5108b0b159e0a6c0948fae836b163c94b81b50b1e12c41b3874b0b4a1a3c09e82970bba17441f18795244601ac5108b0b159e0d440948fb480d73814035812e85372c2c2138b28800b03c40024085a00a158c2c7801b09620d9c04288cd0e960644490883702760c7c11192b3119a08842c7829b0bbe12fc38f913e85370f74263868f053a3f8c699827994422c2c2b98ace8447163c6ab8f0f0bbe0f643ad41918646149494e86fb0dfe1114220923d018a39f2042c08526c20fcc7d28440810b163c3a58521010a104c20d860f0cbd02162c784b10a42144c3a58367010a0ca440686fd061e39fc0ad89050d1e0644111827905260a6405880b31a661af45858b29084e4a3415642238b1e177c1f585af0b5a0ba414e419187b22342042c31d009a02140c882030ef603d41354191809a144c4ea820e810b013418e858f09621484289874b06ce38942b4827105360a5c14882030ef61e34404813b0b824b1c71380850bbe1d441f1408580aa02141ec85d304aa402425381910446032c85a90f521ae0ac411b92028ad3163c99544b39bd201ac6d042ada28244e432590cc832338dc0c88dd90ad2332a065c45121d642b479b8ed11f5e448c1568237019512c64fa9067275e20da0d6c31f0e3e0dca00dc5630b1e1d2c0d684b1096617741f283e101e20b0400d44b18c5a163c3a5866f0bba0f941f080f105820bec14684ed218612dc25891170c96246a337d2c11d8a17740359036835b18b42c381ad08a7446470d8453220906b69b083f3088248e40628521064e47ac0d6465f86ce2214406815a8c5b27d4833832a8b6f03142db46199baa38ea2dbc0b3235e24aa2c3ce1b22321144887424382ea0c349c8852f048516166128275169115c65d282751661155e38084048a5f1c042fa85f709af04cc19344d59aae3c3c8cb44cb82522c2a23ec12917e1116676983e99fde1d621a8c47116250c2653f81bf19a109ee549812917d107de323835323f61c0c192417f8bd21a4c297406988fa01a4085c5510abe346413d836717f6156c22c810b1542341c0df8ce1013610545cb839f02fe04540eb8cf71dba212c964417f837e04a40a4879b0f321e8c3d6883110ae05fc96491f502a20d4467b410b9a322cb468a8bfb04322a8467081291a2227dc38484d518a217040858fe31f09066e2f18219037e1e6c3cf87990f46216c43587eb10ae351c41c83710c5a0cf419b91f50b9207ec0fb83e905761a64184819b09ae486a22cc55f06ce2fec5038459082a106446b92b30e920c8c26544598e3e2a8468381bf19c204a468c8d1113ee1c2422c8149022a1354628830d076a170437786f7101a2544148837889ab2a846838213837e1cf410944598f361e8c6ea885718a2197c8fa427b8abe281c2ad827b0fbe2a846708bfb025234f469d8d07037e3464304855718a2084e1cc827e80d311f48028aa11986084c596806906ce2fec68c8a070ae2344422c854f0b1e351467081290b0e1a3c140877b1c0e04ec6e444599542330c0348d0709aa06fc2e4884f1046103422c45719542330c596806906ce2fec50385850a9e163c6a28ce10252161c2b883d28b0f3d344fa8dc88b0b330c5508d0709aa06fc2e4884f10a21e743b68879022a085492092d9172d084e2c28a070a9e09ec6708aa117f61f7c109458599862a8468c8d0709aa06fc88c9037235e43022abcdc3006e2e5223ec47d191912f68eb904088fb157c2ae8c8b09d2317c63c84d5151e074c82740db86761c8c2c585870b4e036c2ab84bd08fa161401281628b0f0ef49d8455582b231c20a6c501029a0fd42c344e1873a1f02265c2070001126e0e0910688b71a2c7fd4455874645d419744498c1a4442216c1590c390ad678484cb0eb5002e224887d06b20ad400543eb8dfa210c1c2875687a74e8441b841b11090c660e0936e857b1c7c2a48704842b1fe44bb820b1d3a20bc9d0841b062d071618c825b02f30e4c780909c829b14049c188488137082c20a8e9c80f301e404d8acb1772291439988ab102e053459f9287038a00d45f2414d80f2026c5dc872b06de05345d4873d072a24b43798bec829b01e404d8a4515962ee439988ab102e1cac1b7878305ba1a845fc409b80f21cac1b787110e5a22ac40b809b14c628740a68a3505aa4e241d083a314ae46ac476849b09b237cc15e80a511d1053603c809b14c62874388872d1156205c45087f7073a053452b83a30c3a4dbc1e68159151e0b7454288e7153d) (q (ReplayFast.packedGroup 6 0x56c14d822305db137c27385dd0ba201aa14dc921106e009c08f831f02b609aa12ac74903721b4c17692f3114907963ee93370d59008e016836d095d006e011801a82e328842658ace80471a242f8861680371a2430b87010bde111a00bc01b002e05c4011802d0036009c00983348047005c00d802302e3081c0034023805a008c009815b120e001a065c1290121005e00d8017040e208401680170646075c1b6801b03c2080c1b380130ac6163c0c88525119a177406588cd0b4a02840028769025b3be4098812e8197005c016836706da006c10385630b1e064446685dd06461494174874b03ae080c011813b0536166439688cd03c6078401380130b4a028434790e30ed219240f280030bfe05b42458da0802f00b400d80270026197c290801680d722f434d4017805a0db400d801302b6008c48380270cbe3f942b1836700d6088c2ee85d10b4a005c2d48426802f009c222866d004604ec14d85990e5a229c43580cb0d0e005c20685ac8197166439685a500e2009c222802302761a3c06582650cb217fc59c816d1b42122c71b406b805a006c009806a8197001413b8ab3154a282c5568129081a3ea2035c0270cbe0c3c28a89d48037006c1a18006808f29d42698a6c80370d0c0968047009a00b4107815b106a0c74191836d080e0d9c2b1851d1e3a1d9c33682970d0e1dec20e878d003604ec46783f30e161cb445088a710b621ac3b183011c4a16b443a848d025e3be40358e2707b217742e98e212012095426084a7019605c48054301808e00b40ad812d009a0d0c18e877b04d5011e0168367124204ec096836d0686101c2b185210a3a3c74194880d06020054023859526c208b434e8d3307ba12cc30780a7258616940e545958e021bf473f923d0b2a0aca180c15b065220341b389210276113c203836d1012382c7138e7f045a0c0434ec29b0bfe166439643019a660f7418084b30c1f242411a82a68bff229c41288a110b619b42d686870d62183c7e785ff164e1bac9ad460f963a2c848498b068b5b229c43588a110b6005c7e787e91649005e58e8b21160e005c58f4343825a00b4209841b02b604cc32f860f1e3904b6016815b025a24842768007005a0db40ad812d124213b41b38343089e158c2c7874b106e047c0998223098a169403887b70bba17442d685a9919616a22d6c22d1a660f8c1dc83b50b5a0a74343938e8b5b1a3c133828504ee101455a8ab308de2592111c02d04462332276d003023e241a26bc5dd119913066e483331c050d0e016836d025a056c49085630b1e0d0c41b444f8e06140c223c13306510d0e08f831f04d504b6016836d02b60c8c260820d06ce004402281d70ac6163c0c88007119a16942ee8165020b3cc4082811b9b6e36840bb8de8820b113c1a7401b8792006c034402d8c5a00b203bc4ed1199019e26784d1152100b60168067065601dc042c51f116501de033832b0a42019c3d5811b235600b43a18e1f000e0c9418787010dfa1c0c2b1808506862334110881d1e1e111c34e866a80cf019c01686831a8a22cc2b181050e6d019e2d68077009a046c3d7812d00cd01de2d6802d22fe1ea403b87af20ee0c1c2b1858f0f3a047c46082850f16135a3d4c02d22fe157439b84e90dfa1be4193811f0a3e412446083070f160ab2337c2d702b227922d6c11b074d135e04282ac823700b403bc6871a8a135a016c02d065614843cd802d0b1e01dc3d587af0b5a0f941ef81cd0bba19bc4ed80070db2046c466466f8f3600b419280770e02163c3d445ad8f36163c03b866f0b5a276c3cc47c588fe12e22d6c79b0b1e01dc01687ab064a19bc37e87af122a177c2d6854908fe24441dc82fb01c612e23d4c615265519be33785dd0f510d0e73a803907bd00b603b83430f36163c01689db00cd00b61a1879b005a3a8c00347c1919a48e436c402d88a619bc016434380ee1e6c1a1804d0b1e14846cd83270f5e0c5c3a584130d1d1ebe0ba807e86871ebc3cd858f0f3a01dc3d183428f6309a413680b10182031440f47af80ee1e6c2ee83e50f530f8407882c105f51e8e93f926c8f3f28e45c08b4316ae2e240c58b7c836b37340ba82b8825b081c209824280cf0134290806680ef01dc192832b0dfa06d43d1858f1ffe001c1ed852102590f6e1ef879f07c904b609683e10bba114a096c3db025a177c6b888cc8f471d0c2b141b580ee0cac192830f23561eac81d81b507ca131c14e41b58e021bf41779155247a00840da479f898e0e1414e479ba00a158a03bc79b00ee082c6a2829707ca1e7c9b085dd0b0e001a3cdc69f0ac5135e2b187370e96041637e810484870c5c26b4093823a0c8413540778412080c105809301ea1dec20e883511c60fcc29080768127024c10582430e920f7c1f281a10f361e7e1f285dd0f311e764a985248f37082410181d1015614bc140883506421c1438d856284873514049820304851e6622980068487158c45a871b07be0fac8d781a105c20a84121938e81270a5c0498d450ac509f67b78f7904fa39823c5c221247219aa0b6c44f208a40040b68ed08f072304368472b89d223320ecc56103b103b607693968da31994333808f05091ae610c82a68d431acc322449f9b2a210c24f4699a2aa378c1f14697a4723c3c1f992048d2b461490446758e923fea2c4c4730b11) (ReplayFast.packedGroup 6 0x1ae002860880a714f48928794809f43bc0128480800b013c002815b002e11240278521086a0012027c00509860014035815b002e013c18e820d040e01bc02985410a720874305877d08863914246405380d60f5c002917f009e081c92e84d9002e403c00b815b063a083419180530e96182c07b40538e92184437f86f90f2e112c2a6404f800a056c801802b8c2a17c42f78132800b01ac002851d0e9600ac14b9340805701ac00b80050a9e1474223874b07ba1484406800700560bc414c868700a6046c2a18d1d238205b40368147076500ae0028521000e01ac00b854f0a3a111c1ee891f0056150c027811b00a5013e03580050a420f5c00b802b0a862034410891f06ce0f7434c851d09fe1dec45991251c4e046c098842b009e2832015c0050a422034410806b272a247c1b3800706521bf400b854f0a3a111c1ee86990ef60f5c01580530236020e94a875880a7019c76d904f02ee3d02015c91f0a420ca437e880d0a3a0f5c1ee836711661b3405180a5252a347409b90092382061c253816d00da0ecc0a380d30056020c21582a7056e014a0b6ce3d1b3e3682051c4ff0a4e0b947bd8e270312046c0988d910056028c03641319dd604c4738411b855a046a027c2a70666393a002c01700d60f5c0b6806b009e001417882970a59001603580f102b6005c4708004809f01ac1eb8017009e0bc401784e8809f01ac078815b000a379479986cf037609549d2851f009e0ca2246c6d32369112618e860d01ed111e79984e8886b056c14a442b8c1e36421a8c35116590f4e08f83908767413c2289044855b3edc98840f7a2224b7c27c406b802e153c03540e596062bf458086b1076501be2f5806e80d703dc00b80e507b20fac8d791ad07a601ac448842a80d70f4c03580e507d646bc8d683d901ee005c156902708571af406843d380d603948d791ad07b2005c18e872504760f4c3c6816c87a746bc1ec823b235a0ab69a0816c81cb005c27f806b063a0394224806b01ca082c10680a1055a03dc1b38017063a08ec71284ff06460db40eb85250e9218441f186f908560eec19f893d02ce0f4a156c36700d6005c18e80e504160834050823b1c4a13fc07b832306da1a241f193a906f24e1415683b52222029449e860d07a704142b583d307f3156477c43d3960604b635892f681cb03dc0358323063a005c09683d304060824072841d07f24b7a072c4ff0a4a1d241f180e50536150429c821d0bf903968a386db0daa03948c782a087a713fc83b9341060e4d0c3a483e324ce0ab414d85410a7246842fe42ad8daa4e143a9872105c904b600b806b063a056c392812d00d60c8c18e801709fe3b940ad82ad00eb13a403a8006855b19d429241c98f1a1492096c77b039101be857806f005103de035831d002e13fc09685ed2221028e07b80a2840339547288f2c825b0d9c0358017063a05ac27f832302b60ab437c85f9025a0824343878d050a0a040eb83d30536150c22181130166030c8d78167040225e21e9c6870372451c36d865d0a5504b62fc81e70df2389483b934123f2083c022810d09d20a6c22180c3235e0594003812d06820bb67a08e85209d0ab600b806b063a4a0214dc4e9055905ae2f98ee480d701ac079c54f002d01d619f88cc80d7056c1b380f3065220343818311061e0a54003816b07b20fac8d78075100e37dc035829b07a6101c94d851d0c6a22cc133814d0c6a0bb21e9c5250e921b6a14dcd33068238f489690f51e823ee494c90b482d703cc0ad816b052b21141e9416b81e60ca41b3830f00d634cc079832906da0a6c28e874b0cda203400383e3070e0c3c0b5907b1166247c3c086b109ba0a521a1c6ab26d10a6e079832906ce0c3c0358d3301e60ca43818525101a0f8c1c386fd000e0a6c0b5c4e90682413c7a0816b20150d0626784d116310a6e3a480070db606e48a384c50ea60394152810d132e09dc14d8a0a866b1bf43b7843f0ea60b92079c15b002e03cc1ec91af235a148449084ed02db1c8400387590a7a2332079c31f02b6005c29084ff1242047c07980710fce02840598e9d11ca001c46685411c9503ce08f89210a3e005c27f852107c64a4c18f815b0e96239407e84ed01e613a400388cd067e14e2079c4ff07c622cc003863502da03cc470416d9a661314365816d143228745058097093105b66998527053609dc9038f1f1e7e15040b68301a07e38ac0a28fa882db05b47188e431bea383c21a8e0285372ac45598ab7037e425c49c429584ee072e97b8aba81fb0b2c07e402d998a134c658401b897e27fa00bc02d06da005c25784b0802f005c00d851d13b6072a111c5610225072e00d851d0396005c83d93408397006c00b802d02b60d9c490879b0b1e22cc2908513065220341e986fd061e127c78e826d04460a6c116830107ea470495f81cb05290c0648f858f1166101c96382ed07ae1b343ab42ed8db234cc13b8691155e2acc1a08ab6853739fc1f9859484471bf40c8c5d126c501ae34c83eb0451006e00b802d02b60d9c00d83230f36163c45981910a4a0ba428189db000e0bb414d40238de2372200dc02d02b6005c00d8007002e00b41b6856302b6008c45988370a2a0c7c11181330536137c27385dd0ba22754035429b919a1f0422083dd097e177a111c02d002e008c459836d0ac6))) (q (ReplayFast.packedGroup 6 0x13665ed893b179d134639e873b036a2d2c60187a71859132e2698f0689871cec39e81b51696300c61680bf89a602fa260c3a317c512e683c8fd50e1a2e9a258cc39276a301a118c58d0aa208c2218c31301ee10c41ff84c10ace205c265873d26de18ac83c443183a60c4c07b870709861cb426888a1096212e443d407b967201ec2d2843089a31cb4455881720f21cec39e81b5149e184c5a5417d8d4a1c84975817c899f1a940bec17d0ea912ce18285e320e900ee01d84b3099e19ec6238cff112e2fba267cb4f1706225c59e44cb94a6301c6238c39254a2d3a261c6e30e1a1c449ad8bf4808301041c640eb951629ec1d48a82807700ec07544c199020ffc63a8bb522c212fe269909e89731cec63781bf1ab912ce259867b0cfe3202259cb650cee2d7a258ca65147a297401d871111f112be5ab8a3910aa2df2253ca9917e2312442a8cd8893f0e7c1ce8b6683e305e40f8849990ee122484e444f850a05ba0edc921023e113c0ed448d86ce299a006c00d0dda41e2244c0c104d23c02241cc8d25622d9a23acc7d181219dc3e441378e5a41e4450915d0a1e04dc2e244359bbe0b644974143875620da018c2010062050c04a440f881e04ca1a1c58f050106665518a67033228e2156c343154501be0378b990cee2e3a011c2ad004636da1cbc3970869115e78787b70da510ae44d88c9085500ee01d86771461114e20d890e889b02948b38848889731241258b8e889308748d492fc8737190c7b24397872e0e6c607444782523ec221acb57072a2d9a215c31b0ada345220ec7030aad101633c867d1a250fb623c840487cb2d0c5f48bf1012e134c29a43af82b20eba1edc8f1053d0ade37c82b6876744f4963402d89a200b21c8c58b226d0db66ae833486cf06fc0de8c7a86872ff40948ce2866b1c2488a42e1873a1f3a15bc6830d52198a153c0a524f20e3a152d0511d9e345214ccaa114fe2a2452c8a99031e28e214bc911124616f42d9858884ab17e4013892304aa1ad423a8fd084ab247448889230f02095214ac4790511095635a84750281061e2cc82430e5a061c45087410e761cf422b8c2e848706d407a41cb8e761cf461b41bb8e761cf461741b58e761cf461a41a19a324bec68941878e5a41e4450885b030d06261d58f3b08d9061e3568ecf0b9505062fc866a826f216c7674131a66e351c54d411b9c3640dc0a28f9e81ef19e433e8681171903ae01d8a3680df19ec33f8d128097338c5518bfd18a634240c58cf8807719ec33f8a9680231c0437e86b50eaa12ec3354005802e153c002801702360d9c833807d13ea222c05880af01ce03a407583290026004400a8229026e1c0c37e870100760f8c0598343088601ba01dc11b000a419c4fa880d00fa02c401d80e906521c0c37e80a702b60a5402540a7853a0a943438f4880970d9c1b6800520ce27d4406800700fa02bc194803b01d2039c4458011014e1c0437e8703026e004c0588229002a03ac05993af002e099c13b83e30262110c2a681d70ea618bc241804b02da03dc0338187031208cc80881411e2d062680b81411e35061e75e848921e104c640e84a3171604c439382a7046624220b6d0f5216a08cc84441318d62072a08dc62d000903de7d4844d1f5d03ce34383da800b03cc002406b8e1220a200cc1e520f1001600b80191f26366c3d5800500d60c2c394821d09fe04748d08e4707da150c8ce406b80d613a400c87ab002e366c069811d000e0d5c105895b036903d621e907881a71484466404b89d20d0476d90d7228a45243258604803301ac2748005009600641959391064e23ec1888177000e034c051845281a7001400c9391009623ec195806b064e0c440bb80d3000d00660358019000a005c08f811d01ea00dc7d5879701ee0c842a284ec81ef00dc7d580f7064903d6035804b000a13a407a830d061e0c8447d8007026604c41f9845281eb01ac00c811f023a012c0028017064a03d408d82032746391a08dd1b5060e110a07ac06b00db148414d404b800a0064035806d06560c9c1888e7f009608547d5817680970c9c274800708a6012c07a8e0a80db001400c801700d613a408f811d00da0c841c8823b01ea1e62036c11f11de00142748017064a0c3c036811b0266107404784b880db0c9408f80170e4a39d401b8fab00da2442069c4e90b0d01b618b83111e4e0cd200cc005003246bc1f2401980d613a4002801701a60cac193830f00da082c1048019000e090c08d8e252296043e1a0810e80db0014193831106561ebc0b68177060e110c036417790c64ea43a493a082db001419383110656005c2748e7f087e028c431879881a7001400c80d306420c3c08e806b09d20014099813107e613b43cc4131823a1484276829a823710fc73f40d380d6001400b832501a6082c1018019026614849d1829a803302ac05a801881a70014192811d002e13fc3d787210b5d01b69a0829a80d701ac17883a700d9028e0258e0a80db01ac17a801705e21ebc470406b800a0f7c1f281a1002e074405584ff00d61eac6cd8f9306161ca44fe91a1023a147c2978797050a17f483d830680d7001400b806b0a3a14844ed907b26860caa035c017000a0f7c03585bd07ca06841f58dcb0e4201b48d791ad05c2028c8c384b8814713fc037c54d0ea61b62036c7d11a3d) (q (ReplayFast.packedGroup 6 0x30c1dd89b881eb2c4c5858acf03162b8a012c93d0b32009407a43e582b213dc8b440258b3224f430085690b961a4c362400386520c9c1b780050ab612ac0018643099d000e194832706de2274002855b095638940fa802520ee05a427a874903ea03dc83b8169060e227471281871ee2072c02583e5080e125c00183fb21c611ec23680b32521000e324866700061a4424544978396334467584f7092d13d607b8649030e3dc40e5804b07ca101c29284f50dfe064c33580030d22125c245c4d3091634b4826449797d234146208d010e2a0c140aa43e58096072c7b880f70f160f948d28a991a0233cc0c58cd8830f03dc0c341e999fe340c7198b86804b0ca4193836f113a00142ad84ab1c4a1a140f485ed092e018c3228705004a11bc1fd86910e9e1d34385813b02d2090c7b881cb0f3e012c340866f07c60b4435c86c7110e20ec43d86df04a60c248a98b1317c212f467a46b996362fa435c8d048cdf012c3cf81b301da19bc129c2531db919be58d8cd1188219bc67542438e5a228441d879d03660f8c16887c11d32090a3e0c6790d022dec5bf9153170d1e763ce87af84861b1639688a70eda3a6436287a705ae134c3d4c90b16991e9e35886010e761cf456b479d8cf21a045bd8b7f06b62e1a255d1e71da90006103820d000210542b142b7899e0adc37c84aa8f374e84183479985ba43522d1c36f000e419c2228e1b26823a5a1e0c3c11e15069e2389030805f00bc2d181a721c10f466898b8f089634046418c4917e2070416c83d08f17072c62491a718a51df601a842d19ed187e62880351542187c67b476f873a0e64607451b9b9a075c28d85628e871c7c972913b0c7d1d06273881c86e71e441b9473797de2a5c0948cd68983130461c40cb8e761cf45a58c2101962e82394c73b0e7a293a392c9f70ce2416213dc27b19a10b3e1868df3213a030c6d289b8854b4cbc44c81a110ba0a946248d0d171e344416c82ce8df70a940d046f1989233cc66c91571a011b5636a8c828dd7337467a893b1a091ba662991db17fa483467c46e5837a296201ed10f220a00f43f044af895e2d9a2dfc5ad0b7e14aa296c3130a5a06f41cb46db8df20fa40d48112824f049c35e438987260e241c6442b8e1210aa2c1cc4d19ba33d45fb805d172514ae352852b205902a660381c1187101ee2d3858b00f6160c37d80a88b2f0c142cb46d598920e8c5f84699a3260c4c6888c4919e6112c0ac84711ea5124e0e084928897112c68846759a2231245f88cf3171e017466c463b8e761cf460143af98922fc46808cf3171e025c1d7462b8cd2198c35b8ed48bbb0b4c66d82888aaf074c33a4117802a19f40e985c5022a0c4c6c384830aae045a054c58b0b4e02a21afc72306be15dc3ac40fb8532490418981d3127a120c0de85dd0e1203ec34c4611940e260c4a28e7713c5155e00a83130c22155a054c62b015101ae4818983133e27ec4f181bd00d5150646c894711b9142e285863a872f0e5c900854123b50bf605580b705fa16521c4c3890e9e19aa354caa3153a29fc5448a93154213dc2c98804812b11f404a469d9e3a075a34dc38d111e3bc232fc1d316ce197c5dd469996fa2e048848b888ceb045c533465f98da123404b9212895f2d0c2578b888c97074c0de80fa8c871be44c8462f893e2d9c5dd8c6d181e31cc02e8c8c8c57174c3744613827a1d6c0608962822f28e408b8a928bbf06f46ae85de8aaf155c55144a783a6127c253447d88fa3362308c709037a1502307cd1917fa338c5cc8cf900ba314a2d5c3ff0b5502fe0e993bd0c1202fc5cc8a03012e3a6a304c1d30e120ffc6ad460596ce31cc6078159012e3a1a2ffc9770f2d03666468c6d091a31ec06c8c728bbf06f490083a1071e054476345dd99e6336468880d91a01171639e873918a1120e2418c8e8b6749045cb8ea5139a2e22241cc830906322221ac1bd086916b68b892070ead16ae6798c4926da2fc2296ca930a5a45ea2d4c24b07a1169652c8aa31472291c5338ecb1541165605b80b91206267c4a28a0714121af43ed4015802a320a1b1c363005e16ac06191c28aaf155c629453d98820e8c5f441f38cb207ca253c53d16cd076e406830d02ea076a05fc4a70e7631cc67580bf170116262698814894f127c43d84a71066299c5dd8c6d18e64b2463d458783a61c2466c83ff153234d45f844a78e8e21ec40b8833110e129c51c8b4317022df49648b88894f129c8ac45619a0233cc66c8a99243a2fc22accc531546323c2abcbfd19c6215468442ab84ce1e0415545458f021f4c3ab45418e8e480440b8ddf16ae0e8c5a1453d891a03ea29ccb6716ae28e45a1861f1701129e30987ca802b129c6804013802a004c35b86b504ce11ec33443e98ac20fa20d4c167034e06a43ac45358f020b1c1e3802721d114b652c83a3148d149e04b85268087200402190548a5722543aa40678cfa33fa023c067008d149e0ac89dc8a1f114c94043ed8a1a0fb215bc6830d4a0adc26786d70df24e544c845098b764b8215bc4cf21c60ada14ac295026513ee43288b086370c6c0dd90790e1e1c3466944f983a60c6c45d444f9b9a113a198c1bb25ed0c6e19886e50dc61c3418d833486631cb47d188a110b614241988ecf0635139e359871f015a44ec3ab44df8e761cf426884fb1861) (ReplayFast.packedGroup 6 0xc940fa84f8857f0be415f80790b8a489c2ac84af022a361c253852d05b235a215fcdcd052a081c70f426780f22fec36f8c8c817f02fc03d8003062604546c3826700f218bc29c92410c96155a05fc07b00060afc6c38431017d0afe001851f010a04546c38627066101ee1cb807b057e0c1c2ad85a2857f0214192407b872e01ea13ecb6516aa2e443dc8b4080f7021400181151b0e03f403d86890f2601e4317805d0a72463430f82d504fa0afc9cc833d0496027a19ec0971d5d01ee6c381150662156c03d433185f201e4189862f0c1e017429c82dd04fb025c75a40fd8d0a3512042c0030e7e124c1b7814d01fa021419883f52326361c1918f4d022a0a2416985dd08de009c385826d084e112c13e84a316862e4c5ab8b7d14720c1410c81bf02520cf40a487a10fe1128e0fc848f0bca128c125865310e6217482844a3989a2eb452c85651855123e6708bfb1542025c0948e5e84fb2e245f48d0504f609f2225cd0d19b22fc454c844b043204a47bc442782e22cb458d8abb15c628840488097049606fc1ee8e8c87eb0dbc0028085066216648c983230b1a0a24169846f07f60fd439688a1113e22a443887eb10a6108c24781e5094612ac83c87dd10fa1a441ec84b51e66109a25ac6d920c611b21ecc1b307b24d1c2e144ab945e2e145bc8b3b118a2d320f2c1f903ca3862247d1930d5a11ae06f92f68847464c35884c286631a0c1bc416d8ac233cc0ac8c4881eb03d4510408582da0214123c79f0cea01740fc8246825b464c096416d8b32361c0ca836f029a0c8c290851f0e9622cc3368247127a1cb44548853025a056c0fc816d07ae1b343ad859105971ea411785c282db108c0b68d3309920cc2117d0790f5206fc25a41f387b246bc8ca875a82b724f435692f6825b24f409640f581ea2c6a07ec73f0006124c1b78323029a056c07e8921023e0a241bc868f052a0a140f9414d857e08bc165814c828b149c54c40fd8006065408f873f09260dbc19189211b0e056c7a685210a3e14543a5868f050a1c1407e877d0c261e7c16b814520c611ac13b90f521ca196405e41458efa1f243e783d7057e12ac29381f9028340447bb81451be903f60ca80f71b0e0dbc19187331142216c3d381410992418c23583e301fa05b40c383318e4e08cc755848f215107a607b86ad0661050638580f7000a1f243e782d1236a3cec15f846d07f646dc013939502821a443a68e991d2607a23e7c3e301fa34ca3e4c3dd07d608bc69947c3a0d6415c11b8dee8f1731344a48c0e8f0734040e08c828ceb3dc433a452799e6312423e85268efb05c47c38aba88f72ce43e1847a8e7f000c191836f000a056c490811f082a241a37cc6930979160e7b8860f0b0617a434986c5168612f45c445839ee2160a362c2d70d261b1c443888910e221a485d930d175909fe0b88b2f16362aec04b81bf1a4a09fa2b2c12904fb086413e44c389ba4bda249c39706dd01767b8805c872f156c002410f8b32130c36240e59ad20e5a006c00d02162c6c57984931605003638380e509d2043c00640e58e7e19e407283410ac9017602e8aba85bf4ed40e0859105be0f3a2e6c7970b99198e5f48d050dea310229ec68906f114d658d8b2315e62b8c87992748a1301e45dd8c89191e4c34646439780f2171491383971406070429e922c81e31a9408686d3272648640788e350a110ebe189826700f224f4997862f075e1b0c384818f00ba1d1c40b859a84cf1a0c35284cf0df22644331853525c212ec6f385bb004e0304133405d96262cb45858acf00ba2b8a36fcc5119ee0c9c68a409f989a2eb461b8c51043211c404b9099013e3aa2361c6c31575165e0e58c7319062bcc5b38bbb191231b46078c8f09ee1c242cb46db83961b6c6418af316ce1c240fc818505ae323a36dc06f03960ebc38481c1072d165e0fc85968d8b0c4c07b90788d872d0c5c98b57064e2e0235cc77d18a10c9e0ac86f48007000c1934655a0ee1e0a321c1d70ab64d02061c2d71d31000e321800301860ca2303ced51db20ee40a644699546288454e8a471526117634985e9097905361f583e2825f0bec1f140c386de00142c6850103ae0de43cd844d080e1054234845d20ee47e4963870b025e22cc7a5814d0186058a097c46f0cda0dbc002855b1c4a07d434786550c0e3dc40978023154629645498a990e7a1c24446412f9ee222740fa83dd0d721cf48d28b23025e2e3a35ccae316ae04be04b812e8c0f1cb4450885b0c0e1ab4361873d1b06359c6c786251885190e0458089015602d447d81cf06de05ea0c5cd0703162a8215bc30703ea0adc123461398a633e4156852782b23d5a255ca59148e2a242938a3882171a0433c8b9880070c9c1b78005065207d42ad8003021612ac123418f831e2e22123c6131ee21e7c14c8675031e03d40c5824710b24142123c7eb048e2f8467a8c3719960c1438a8df0848f21bc4188247175a4b24615418b98a233845fd818b19ed063e6688c4119d6063c6834613a32624f42cc81e50c010f966668cfd19ca0f9461c44ab840e08343bb88350db605da085c003064e0dbc5ca832903ea12ac0c3893d000a3dc408586750b97179419a44ab864e0dbc00184f5000a156c1948001091612aa27aced31fde184a255c207041a20d408981768917059c77f847b8182))))) (q (q (q (ReplayFast.packedGroup 6 0x166439688ab102e22a442980d78e760e740e082df26b60d6c61440cd98060e740e082df0f3230d2054c5990e0e1cb4450889f0fee1fac05480cd085a31dc63285e30e61033663787b919cd02a63838c2d180a1cec1ce867d10f50246012805d010b2b5c568876b15a9017602e873d0e5a227c45587eb102e02141ca83a31d5a4dbc19783cd26b6077c0e3924c810b11941d48ae680bb0c6457440258e0e2c3456c8b05162e47cc39d84f70965004e2cc800300221a1c6a281bb0026001447d807b004a1cb4450883b00ba13645d2407b82561a94037c3b90776086c266405d83761c1c39988a1113e20ec418802500ba01bc49d8cd70cf24f1a037cced023233c202ecc2f184a4b24529402599f630e408c8cfe802716643538013004a01bc02e8305180e02a43af406f976a01bc5f1405d8d4e0174396889f0fd60ce410c908f18f9017663a8cfb107a30e2012c599004a01745da806f97b61dac5e7405d8e5a227c3f5805d00de319c1d18c2480df22a442988a11076164c3f284b10746155202ecced185e1ee46384025898231d2009cb0f15b62c1c06b8b148023026c105801706de01bc192400d801a2f5c3898bf6801b1c5438b8cdc8007000c187801101da09b40128013001a01fc00287030dfa241418891f90b1a0de41d5813b106e4b1c347831f1b0e0b4c2398911052e0eec17a888301ce37b455d817101210046009807b002200941234011801a000c18786fd0556004401284870026072c9de8f7100f601fc0028703120a0c4409d80cd12460f2c02e83211b0e021407e40cd80f6000c2438013001a012c012816d000a01fc1d5830f0dfa0aac00887010e060c7c18e85250e9203d43cf80cd0cca0b5c0fc83fb0d6e41c417d80e90311004e00187030dfa2414012800d002603b403f800506221bf438191f90b1a0de41d58837258e1a3c18f82d308e6244449183bb05ea220c2648ded084503b6006807f000a009400180cb861e1bf48fc858d052a050a009c003002624f401291930b3201ec37e812d0e5a228444f88a910e21fac429815b03ca12ac2b48ebb045e0b2c2f285c90b221d54348864c80270034001830f0dfa0aac0088025090e03dc03d807f000a1c0c48287a700260f2c491805d0642021678180e90b41004e03d8003090e009407b800d0f4e0c4409d800500fe0eac18786fd055616643818701063e0c740c381e90a4a07e43a480cd0cca11bc34880130f3a028412183d7045e032c394407b872e003202ec3110dfa1c0c19582c9060e136c2a5400d804a000c37e805d001a464c03d808502a601e418887030b1a4b1c7cb831f04c1021603d805d004a0eba03dc05d001a01e42e2802523260c4c1e880850856101c08b81d6801b017401280030e061bf448283110e02121c03d83b308de023c1b780ed01ee0be437e91f9001a168436e86e316362cbc2658af281db0dbc2cc800d85f20c3c37e91f9052a16840eb84070756003203dc05d0006121c01280f70626043c36d849680bb0094001854900f601e433a862f00ba1b0c13382d503f20a0c3c5407b80061524012830f0dfa1c0c24382ab05f20dbc07685970d8601ec1908d8704ed042e2ad800681db0dbc0128003090e03dc17c85490dfa1c0c482807b064216843d3407b8b1e1494195879b00b3013402c4025804a03b40bd8217113a000c18e832100f61bf403f891106aa0c44002830f0822176c2e28f71172a075c0c5810b01f9009603d8003000a01fc2ed8311061e104410b832102f603b45ca81d7004905ee10b889d00060c74190807b0dfa01fc488842f070e0d541888863000a176c38086850c560954322846f07f611e43488753039a0a24337817a851316643d7837d0f81073644e81cd02f509fe58d821315c5085e001831100f60014187807f08221c0430a40fd84fe2882076c39700f7000c03d80fd042e01e4076868906221c0437e83790eee18448c6886308a6107434b8d570ea9085e00187010d0a03f4188862b12b6218c23c816900f62274190831d03a605ea07ec07b0006387c03c870101da1a2430b84531b9a1842076c703010a16349b8845303ae0c7c15f408580f20174085826680f7000c188854900f60c8407e80790c22218c2c793a080f7000c2a4831100de01e4308845309d901be4ad845323dd000e042806f064a001403f8003009203b408e8331060e01ec303820f03ce264416982b68217042c2c140ed800602140378325070201ec2db8005079603b418391b7042d03b6037807b010a16dc1e58003064a0e04303811d0f46012403f8005040e1e5c20a88350b5e03b43e2828907f611b21c0c4c9103103b634286450e9e0f7c07683e0867b0b546da4331840e1732091c6c5191902fe33c872d113e1fac340827c80df02fc03d8085000601bc29e8123002a12bc33f826085b3074c57581711ec1098625781d31e9a0c4c08a8d870aae197c0de80971d21048e001808500f602fc037853d1b9a163408f811d062601e42cc86a50d06167414a82851322158c32a85910b6a098410d86d705a2048c16c90790e7a35845688c0703f22d1216cc59906261cb4450889f1156216c3f5881707aa2bac1ff83811c6607042554123824619f463a83ff24ae319a091c3130e5a22ac40b83d50cfa0ffa037c2f9057e0b640378559095e048c29a42d981ee) (ReplayFast.packedGroup 6 0x1acc70e8067013200143aa87570776032c2dd843b0976408c86440cb819605ba04cc741000502460408085872e01e2040c5f30d6602b41cb874280cf1a143eb83f111ae0882008c0f917c900362f285e91639000e0088003002e019c042907b0d1635142c6800d11f60bc4019816d0d2219f4040809101322f5c5fb8bfb17c238e430d40998122062c0768061107e1baa048cc4d175a03b462840819636035c571400d8006021483d858d0d163514033800d0022171400b876f00ba02641338673019a1c2404885e5060604640408bd722422f8208ccc4d175a30ac61b84f70f1103360668c4881332b8c06b8b22810b004403385c50006005c392808501320f240a684f501ce0464384813d175a2fa45fe8145148d04f638485c5027a01a423481431a0a345c0a2c3990dcd050e2f182191f0a09ec37c82ac827b31346288c4118a6178c37c41199a22344c6808d0d08ba2fc2073cb23165e2884384827e8133005c392800d0132039c08c8bf7175a04f45fd411981ce1c243b787250b8a0464384872510f622643f6880f10ce217428484550df504662e28c4d18a2314c27d930c81cf039c624409996362b3c5718b0b15e621545104085872e000c00b806700221c942e280850132039c3848119006a2fdc09ecbfd17761a4c16e861882330dbc27a8f9f055a043c07490a2821f08b47128e5281d30864199922d1911039e6888d131a1a2fc436a817e81331dbc39285c5189a2eb46288c4918a64c3438484fa810b2cb45948b23165e179434987fd0215019e0018017002201e42cc88fb072e0534033868b21720bc49c0808500661a4404c80e701d103e65228bdd12022f4a076c5e505b6204a074c5990e0e1cb4450883b07ca4f1c3398cd5127633ba04cc06f00f602645d18b9f147624045d0409981324584453889f00c220c46198c272592295a019c68b000a133401984e50c4246043ad4099985a30f45288c3b03fa308a042ced3027a067c310407b95b22b54507890115ad01be61c8c2514a6240461740678006004403c8017072e019c6e185991215019e03c84f51b86053447d859900de01ec3a48099010a2ea45d18ba71756019c51d40858136021439688a1114e22a442d886b10a603a462593c914a903a628085e3126e3f3c1b88763080e1a44490883707b24b1c23d82d3063e21248898cdb0b6a1d440ae409b95b22b7c56e8ae100ce283a04cc0ed01fa021456c407b80f201bc27a814d0e960de424580ed01d101be61c8c47188a310c52980678d2606fc129401792ee085404d820b002e0dbc48b403380de0012012c20b1c3d004e1d1922c8023000c34386491a8a0044033870306061bf41888905004a001447d837902764b0c03d80130396003420281450096026438480f9006605245eb8bf709ee0e640aa401380ce0c44001802502761c0c37e8905000a23ec343837900f64b0c6a287070b32004c074811901db166439688a1115220ec429812a81d3166408780fd022e02140ac8fdf1eae086431440859876308c528821907cd0096033830f00061a1c0128dcd052a1a72012c0670dfa0c0c00180110d0e351401281cb001a1dbc02e8085019a1c240408bd717c22fdc27b893b0bc64742040c00d02f6003404040d7801a2b3c0c38b12819b33cc5918d0d17e20c9c64140858ede00340e58c4d15c62eb461b8c0f1856312410c81c109ee47949cf83a1205a314a02ec1431881009600186871a8a19241388013004a021402e80cd01ad01762cc805d01d902a60e98aeb1f99021606b80cd010900962cc80250152138407440258b320094563406780061a1c1bc800300221a1c6a2864900ce072c006816d0e12024400288fb00f60534025867d013203e40a4803302be2f5a019c7090292061c182870902920e640ac8899116e22c442e87b31082494c49d86eb0706274418485e320724e7c76784bd0302102c27e80328293084c54440f999d62c6c5f48d0504f6056407c40998e1200340e58c4d15c62eb461b8c2b130225fc6208a590b2606fc094921d12ae066c0b9814881231c240e580910286071c5eb8be1177613dc2c981590cfa02620e3c00d0ede050c0bd80818e1205640dd8c89010231b20ddc1c10fe906260e0848c830f1c245948b0b0103178c040417b860a33d46398b1304320e8c0e091e4828731ec6758b1b02b2198a048cc4d15c62eb46078c41043207041b781d3064a38948094067800600443438d450e0e16640098091000a23ec3a5807b00ce03f4096811982321ef2096cba117562e7c2698d1a81fb2f645d180fd17cd019e2cc87071a8a019c39688a1115220ec4298119025704ac39d86f3249e29349e48c288257293c9e48c34823319f49e340678b32045c2cc8f190e5a228442d87f702320c1439d839902b24d6c1c180671a0609046a381f507b5046685281f50a3e0ca208bcc2d19d20e6439e9080821f2c3458c8ad901fb1cec1cc935a812316643438d4504e2024427080e901af13842cc872d114222a4455883b10a6205c07e873b0c0219dc06b8bb112762e6a06bc0d712760b7c5ea40fd89c22ecc5d082df1baa2f7a076c599158a2afc56181c10b261efa074cbd90e7614a2048c5990c920244066c0cd0b32039e33e890a819b1664054872d1156205c4548853114220ec066873b01ce300492786f281cf)) (q (ReplayFast.packedGroup 6 0x2af201dc679073a1c448b0907911521cf4429865b15b10066001801906c601e401d8b9917fa314c5978c8f1406346416a85a88077000c00c836300f2489c01a803b1912048c5b3403b800600641b18079006a0be416e836f01c900660048019000608c400b86db00b900d617c8abb16362b3c57190f315e619ec1d181c11d2a35340ea8d6a8033002400c80350e0e0c4c01d804b1022226439e8c3f16aa166c606404b8e0e228c3f791f304fa340c625833d190d00ee0048019006a00ec3408b4080771c4405f403586262bc45708b1909362b3200cc0030462002418984df25ee002400186770076005e2f6895b0a1e45fa00ac73b097100262a78003800600640048a010fe61aac0d7800b078e1dd4019400b8d1602c417582c706e900260058035001200640018017012214042c68725002a0e743b7800500de07d4034844d00960e646208c5314b241440df89a2802b002400c80170006024439285c5001616342808035002a0f24002806f03ea01a422685cb009731246808d131532134c23e89e91a7e34ec19182ae802b002400c80170006024439285c5006a0054384804b1a12323c8ed917a8097000c38f8019001200d40058091002e17143928013002a1c246e6858d0a02021497d856d03ea101c49081d7258e047c237836f0ac61e446e983250d220c5c21c83530ead005600b801480272b8c6208c531892303c0e0922a801700d4004801900060244005839d00d20e646158c41186e2964238884c8017002400180190122005c39280350e3e002c0b68013079201a4384804b012611c40e581590e1222c46e991d90d224aa42b74093829233aa009c01702da1c2439281cb0e8e22c43ff91d900261ba2042c0851919004e3848093010a004c0ac91690c3a420a009cb1300262f82042cb2d00262fea005c0090006006404880170e4a072c1388ae3185631444bf8c370016312201ac003010a00d2049c0d71775021628084a1057900d60048035072e1dba01ac0090032000c03d80171f4a11fc38f81a9010a1c242e28271006a024c67c8bfd19c634640ac84f7060a1c5c2f2824e806b002400c80030e3e06a403d8fa508fe005c9d98271010a00d404940d7860a1c246368c8d18e61c5c2f2815909ee093a01ac7090006006403d80d717ae00d41bb8be081af000c00c807b002e0e5c18287090b8a035c38b8b0b002631b206bc5c50e121d1c3ff889910ba035c35c85e513b2042a06bc709191a31cc2f2917309ee31b2065caf3085a2c4a049c5c527662b8c6158c5112fe30dc005c4f708e21c2445892fb0ada3ba443781fb0816055c00540859a223124679815908e2401a03dc71f0be61a1c35980ad03621e4c97285790319002600c8003002e02140488079001201bc04881f51b86021403d80930ca20e646239337189d024e0fa809101260e6406580d717523b245cf40d78e22458499b88a914ae214c9e440cb979a4cdc61e4093873230e45d28a5322c206fc25f407b80f61944278407b9c5211aa037c3791b9a140438f851b0bba0b4c18f80f305de0a5a004c0911b8602143c780090ca21cb445088a91076214c03780cb073230fa037c06f19fe335c49d8cf080131e3c03d871f0126035c8b08009114e22a43b6885311e60e6461140d781fa0e6409640098e1e1cb44548853114220ec00480cb873204aa004c70f0e5a227c41887eb114e1db40048117025213dc298859113fe43dc34883a10d8e492c19b8c3d04664cda049c39900dd01ee1cc807a812317cc34386b30cca3f8c40e40859a8a1a1c042407f86264bdc2b3881709a1019e5cc8c531a32323c67c824b02b20b547f040198006019c50087f30d562a040d78019000a0ee407f40198032019c00187f3150222fc50081af0e3e44ec1e380c5058201fc2dd91f906de3fbc2d082d880ff019c001871f1402169c0d4858f0fe606bc1e382c1018a02c489d8a81117e1aac00c836f08b2156c4c3807d00fe37b418390772342246499d802880ff2b8c589817102b23d3a033c01900ce17147b88003244e024406583c9000a01fc04980d702da03d43cf80690bca07e419a40cb8122019c00c82f906de074c2ac84af0b4a032c16b83672041032e58d8acf15c62c2c42a8af2813313a40168d6c81230e5c001871f00ce00642d6871d0352020417c836f08b2184c86f809105ae2d5a048c61321be0b745b38c8d05ae3b8a040c2f915762cb457190f31626092c0ac8fe080cf000c38f808100cd0066001871f013201e4002807f00321fcc35583bb0772086c36c83d710fe14bc21d81f68033000c048809900f2001403f80930e3e032c06b80f90d221d542c880ed00321c3c5e684f3148103b638880198e5a22a442980ed171624f400c81f9059503e60768b8b01f20464485870f0ca22cdc5e9931b0496206a08ccbab0ae22ea207cc71101da2e2c396889f106223fc388893d171641e400c8569087a07e42c28a250f524b245a540ed9716056a06bc68f06f1032e0018091013201e4002807f01262e2c383871f0d62137406586910eaa16447ea8ac7243e2832065c0030122026403c800500fe024c5c586b109ba032c06b8aa5159609d456640d78006024404c8079000a01fc0498b8b0d6213747ea40cba6a22c1a049c419082a235c95987490002081c04940998006024438f80678be6) (q (ReplayFast.packedGroup 6 0x2fe558839f0305021650c84f31629010e1f18d3303661df401ec7bf160a2b1c9348a16807742740ce80af025d00365968739001900de3c18c831a220e74065402f808600dc2c6907b007a0214101803b00f2000c1b793910126074c81b8367005d00f600181750086021410480370406143401d80bf0b4e162c1c88581119e000c0ba85a7072200a42c5850d0b0211cc892855b1f2e001c1b7803c81971ce490040c385f234ca029cd01265e127c64181091a21010e0018037078202fc0429077027e227418388ed007601e4997849f061a3f1c8fc836f11821c7c9c8838d022a0efc3a883790f2a1a3c7a580b327260aa48c8869b05b2155c6b2865f037a4854029403b817e00dc001830d00761f6434381610086082406140438086203201dc0cd0d0619b40018037078202fc0429077027e227447681f5061a05d47e391f907160a1440e870b071211dc01d836f272204540e980cb0b0e127c25385df0aad032e6bd8136807700dc05f83070c860c8c290855b0075030e001830d02ea0e2c142838d0cd21b443a7857e817f000c1868175006e021410580bf237a05844318d7300f2490406180cd0d12032a066c379006d032e10582f9041a028424f858d274204541918557094e074c16c89cb037a4082061c0bf00f20214105820d000600dc18691bd1ae623b43c9868905f202842ad836f0c5a452c3be40bf824200da051cb2f15e62c6c8798588813f2ae48208ab0813b0274246400d965a00345798b23073a19c419a409d85ba0e740d0406987f601a204cc67b018502465888b0907522c6201dc007088200f201bc003012200ec01b81c501270c340ba8f19023a09aa048c7710005006e91c801a80bb0eb4828403b806e000c186803b02f201741d88085a64e000a02ec003010a4c9a01dc0370006203400188ed010a00ec0f1881d061a017443b4085800623b438f830d0bd6081c382881d10ee12243b4406f8812145c46640699e46199a02ec48912c1014e5c982191685013e27b81c10b2628140a88393071e09041d0828726660f3a01dc30d07263c044b040399ace35bc11b8d22806f000c1b79391006e052c001836f23560c349c8817903c6012446084990d121a943eb8ec322fa1b4a01bc00306de4e447a6830d02f2043c8d580370416097c1458dc300f2498c6bc90df1f3e428c0b882ad01d2497a01bc00306de46ac186939102f2078c02488c109321a147f24035a342173a017c469154100966858bef0e6e4c8a00acae315760d44596824b21a5002e38f89ff224e1d5c31e81af0b3d002633e86791641000e00480030a9e005400585b1140208c200ac00f015602d405b8fb313d61dd486c919100f20dbc1e3899f130625a446f890280170024001872109fe153c0058a010fe61aac2dc803900260dbc1e3855101620b0400a809c80331dbc607917b1881005627f87490a5e3b94885830f014610fc1d2400b8006004c001854f03a60dbc27f8721120a00240d4800b00f224f4027876f00ba005401b80cd0cfa009400c802d83de09ba012cc0f186e31440e081a6802b01e402e876f127a0dbc0d485bf2482005400cc1d303123f0c80d8d5102b20dec8bd8c72802b01e46078b5715c60b5404f400b8e42133c295800b0ee500260048003002715440024009802600540018009005e323a004c01322be00540018009004a01e42e2872523b6344c384917b0a9e3422004c01322be0054001801900f22ff462980091a1206ec0a881591b9633e200cc5eb0031004e0018015006a0094034876f00263234641856d081a00ea009c003002a01a401a854f004a1c8400985b100a6163468e82e480271dbc00987090b55004e3b785c50cf2004c03782dd10f6221c3648551005901be33c8acf16462c6c1d18fac806b00240348035133e01bc00a85eb0006143c8598af3010a0b5c5b34035806a01a403780150bd6000c004809104163f4c4bb850e81230b74042c2f9276617142f5876f1dca0c3c0ee8098806b01a449480150bd6000c00480350416143c7e9406f802a17ac00180198e421acc27387d70032191a034c015000600be03c80258be61acc2739368803310fc3598dfa802b000c00a876f0032476c68b8bfd18a62cbc64782190e2a1bd4182815919f200bc50191e4803300640258015004a3224607873d0ede000c64191a3007715446314025802a006400180250076012e105820480770b742a782310cf21dbc02e81cb019a134c4404025802a1dbc00c800316522b3c57183a3060a19e401d868d041600941b18b2d163617a4349864f03820904151829f01c60b4445782ff1d2a0b0c6af403b95c61cf43b78b230e124edc92982310195005601d801522be01e400180250096321c6068c810e1a1cf4294404ba2be01a40258bf50bce2fba025c7111faa1cb47ed804a80d308c40da404ba6521ee433e8d0a80770054570873d159a2c9c8af8079004a2c8433e872e802b005401d800900f2006400180250cf201e4343872109fe08c4482863b00961a9c3da84e109a61c4496e847505a246c40fa91431a61012e33c87071132228c8b091f3176d00960128018802b00ec001872109fe08c448286790096138498b80151741012e38391611146484439d873d1ace0864618403b80762afc568873d073219e47ea403b873a002401d8ac904ba) (ReplayFast.packedGroup 6 0x1c142f88d7d007a4de49c38dda807b000c6cd830b105e0c4c39187050bda35f401e8563082a0ca40eb860b041a24f40d4804108661f5497e92ff09ca0bdc02180558c22244c97b40438be217340d588c68083000c8f5872303520c2c38285ed0bde1204417889d041a35f40138d9b172a01048c880ab016202cc0bb86bd0065010617c893d03a60c4c97b80150c0a236c354403d80060c2c3918705004a18347a140278006009c91a83bd0e4600f406e8758807b000c1858027077a1c8c8f581d906ca049431b8756804f000c185832903c61c8c13780030616009c19481e30412023441a808d004e000c185832904121c8c382828503c609647be822b0cc21974145810d0082375c867858d0b2200f2020c00323d61c8c1858032807b000c18587230e0a1784013832905220a2c0fa882f1f82366c6a281d30a4a381c1fc800901ce4cfc04240338eae06a4111402780061c8c1858027024a0ef491a81a506ca1d84017c5f30d460d32013c77900061c8c185800d0dfe00940f18ed50f0203044c740258006366c9ba401385f2028407b80110a6a18140cc89cb037a3922008c0f700fd0036391870503de1512001c0110e42000c186800d0a0e16c4928801307260584186817506de02948d593910a9a087448c401380060044390800d0b624944283803304b60c340ba836f27220a9c2a6821d02650036001830d001a1704017400d802600cc0a58003002600cc12d825f004a009c1b78079235607d4105828b0126074c86f800d013a40da009c00327220044009836e8077151c864403380221c84001830d02ea00cc2e0839306de46ac9c88179020614042d7403380221c84001830d00660dbc8dd83b5254601940684033861a05d48d593910092078c08388c10e0a16bc2f68420805f05e43b840258a9e00460018175005e009401d820b061a4d74148828b1b820ed41f192bb007a07ac01987850d5e125434a91bb08b612b434883230e960a3c0fa825f1ae6054412090b912a21c2c28e80110ac200c402e8aa080231cb4453886b006203ac0308a1d002248ec54d403d861a4d7412b825f03d635141bc91af03e6254438f86bc80770094001802f076a203401d8621098e18d201dc02f000600944068027020204548d5830d26ba096c12b825f237635cc1da800502ea103c1bc858d01260a34149894b093a0f8c2c8857d03fe1c2c0d984c90f9200f413c4027861a4d7412b825f076a46ec84e86ef059d0096001802f061a46ec9ae802503c6009c0248323118249ac3d8868506f20672013c02700060c34017935d004a0ed495a805701c23ce405791b51e7646e444e81e3237635cc0a8800500821a1420a83790b7600ec687803115462a2453f8a930f96119a020c20f1f8e258201dc003005e0ed4186935d004a009c95a805701c21ccc453876d0f9a228c37b85990e0e3ce405791b51e760b4444e81f5237635cc0a880050d0a10541bc85bb25ce343c34880550076010c11f873b012201041d49041030a2dea048c1470401015e1cb802e804f000c01783b5004e0f8a020ca91013228ba013c003005e009401391af03d60c348dd935d02ea01042dd85751f8e00044604041800600bc01292bb004e0ed4186935d03c60fac13480e103d6074407781b3113a46ec6b9815124a21d6c68780410e161a443ca874b0a3a01540188aa304a62a4a02ac7331142229c45488a30eda214c01d804300aa015c04c8a2f1cd228aa02bca911cd229f202ac05500ae39a42e484d316f5015e59d857316f1015639d81a28087010c54380991459010e0219041199215cc5ef404397b215cc663403b8e0e024404f803b0e7648da01dd0411619009e1da830d0bb2174c3a5804105690096001802f004a0ed44068175017e0f042c6802710fe1b34311402780062034290802f004a02f405f857b076a0c34002855b01c21afc6c381150dee46ec6b9815126ba3f8c12083e3036646bc1f584c9124e03bc13480c91c1a009c0f78795236e1c2c2c8874d007609e4021805503f21f0c247905110b2218443787a110a60d6402b8a93090a171a02bc0c721da3a7a02ac0951531010e5a18b7d0ae628e201dc05523261cb445088a910b61eb43d0803b0086015c7b9906920da41cc83790530576065c31284a880af015c06581f90f7e28ba021c0430f86031c09880cb8f7e2a2a063c14f046e416c242905c817f0ed418691bb213a06746d283e30eb6147c36640bd8c820012012c003061a00bc002880d0ab60ed437b935d004a02f4347837923ce0b3a05ec003101a0c3401780052376040c0ba841509d9015e021814f046a425484c84852135010e11982391bfa37e42428dfe80771efc05f40258006203408f830d005e00142ad8d872376040c08a91ab076a1bdc6b9815126ba3f8c0ba828504c609940ed8e1f0052103c385803b078216341bc847907da252c32b841f086e117c2318591018e032402182d107ba015c012877d017a07e45a18b7d088e28e205eca9908fa3ec2012c7331142229c44f88a90f5a1f34435883110a6032c012903480af422483e8485210d009605e87bf237e272401281f909e606dc5118a2b11aa28cc11e80571ea900962698024817b02f40fc8b851676178c10c87fa817b03dc67f8a8b170602f496a40cb817e46fc06580bd817a0c02065c4d3143d)))) (q (q (ReplayFast.packedGroup 6 0x4743d589db0a32148c3828e9d0f2e0c4c00440538002000c1858723001a3c346a292fd00a6156c4fa405380061c8c34485210ab6001c0c888cc8073047c08e89eb004f1a0c14282448027023404480ab016e4c52006c0130002003401e811f023a000c391830b0a2a1c1429985e10be6022405580b5016e0b9c4bd9191027220ac0e782ff014e07d4191811b0f760cd447a40138002047400187230616145400983231f4e362c79e80c100b5004e0018001023a1454006851f20920164009840920c60a72009c00306161c8c000811d023e0034029851f0a42158c28a904900b20f6c0098139059a0f0c3d5802708c242f40599300804f000c006807306161c8c000811d007a014c28f8515209201640098139059a0d241e183a10f56074c6e185dd04e20cb40538d330fce2bac07380390136032480f9029202e009c1ca824c80b31c8c18581ef1eea4e3c421875d252a0d92029c001001a00f40018d450d0e0c2c08e833b02720b341e1882b0e46148428a855b1b1600b44fa908d000e0c8c4668071217a0a7201ec11f023a000c391830b0bfe1e1c3f14027939e18ec578935b15d9003600183a70002047c08e872306161454382800d004e17cc4ea8d7d04d6017c01e405184ee34cc252403d9b9a022c189803c804f0034001830b000214541d3811f023a009c0284021803e00842fe405181ee361c18981150e46014437085dd25ee03ea028c0f70e461c141898285089e25cc97b806a804f000c1d3800d03a60c2c39180010a2a1c1408f811d0bda1e5c02f808f1b9a244c03f82fc801b000c1858723000214543828521074e0be408f811d0ab627d400685f313aa35f413585ad171606b410780070112365c13b84a5128624c49748944801b000428a80030e460c2c08e833b0272362c6a2866d0646058c7af87050a420e9c17c8313023e361c013868f001a0a1413b897325ee2512013c003074e17b403384ec8003000c01392330001004e39180c1078a1272008c6ab0c7d002e18980608013244c02c400180121bfc0018d9b0e460c2c01280110026158c28185010a22144c282800b000220bc1048203050246a4044808f015602d44b982e709de4644028805325ee00c4481405380621eea000c0090dfe004400985630a020004005c6ab0015000600480130a02009c00880530002000c6cd83130a0a05a401e4053815a15e449f40018012004c28885010ac6004401286ff004e000c6cd80010eee1a84489807f0c21004e00187230026004403d80db03520c2c41780091f4a009428885130ab61d9c0294013804a2274001833b002641dc0b18723001200447d2830b0a26156c029d067227e01a2009c02700221a84001882d00123e9401280db0a06144c282855b02ee110483380ab00ee0ae2008c0250012000c391830b00c6158c28185110a261414008820904060a0483d8449235202ac27790aa8023002403185050a2214042b180250dfe009c0018d9b061601e4008816903ea227400984331e7a01741d09193127a0c4c304806100a618148bd818e8027464c49e831325ee182415284828023000c6cd80090dfe009c4c882f9004a018c2b185010a2201e4282816903a622740c9866b0d6e004c0088f3d007e028c0cc88db0c0901e618981d300021ddc04789732736244c4ad92f70b29018e012800900061c8c185806300f2080c10485030a2614141a1855b1a8a11248d480ab20ce001c7fb88cc80f3000c19d802500c641dc0b1872300120c2c44e85130ab642348338069800e135c08240639d46009c004802500060c2c417820700c6036c6cd820d106a019e5ca893d0626015a031c95b0c8a45fc03186b511fa37aa01ecb8b05f2074c03480a30d320a6406c80670e1210d401e4069971601fa032cddb26f20172030c93d23264bda02cc93d00af4bdc30840438aee0d9201ecb67037a16ca004c0030e460c2c00491f723d60d240214033815e49ca004c0570ac6009c0018d9b0e460c2c01291a10012075c292874923d6016478c803d1afe00cc35d83470d56018415091b9217a11b2019c72313fe1d5c01983c5235216ea01ec0030e4646842b1803d06161c140138d9b00d247242fe844900ba008403082a1237211b4124806480d317e40348061054246e423690e3229e019620090bc80c3102428b846c80bb1c8c041836480b3000c00485250e92075c3918025234207d402b8563007a0c2c38285e1004e366c107800f00b217cc7fd893d23260c4c03f83350d31016600187232342083c01f8307062607d418587050bc200d403480f108da03dc262831b0de2072c19a400980061c8c01291a103ea015c2b1803d06161c142f08d9b080e0fdc28e8e07082e083c83d80090be63c846e1805d1b86074c36085c501ce0cd41ff8e048013000c6cd81f5007a0c2c39187050bc2009c01a86490d0e002416880590e8a01763b7933f0d4d016630481d300b2101402e836d234a123439e86e480bb31246808db5190501660e98733114222ac42d88170c060ffc6ae83d525ee19e4640403983a62bac80b901f22de490c128400984e2074c1ba80c90012381401c83ff0c06217c45387330ede101419a400983a62bac0048d5d202e407c81480e703be2fcc3b24057807a000c391830b1e860fdc02c80248087376c020c63726f100f6001830b0e46) (q (ReplayFast.packedGroup 6 0x233403e80b1015e0f1c98e402f9fea368c6c2402d800a0dbc2ae8735002e0c7c84689f50535008601891ed158e04a45824017800a0dbc01080168057284c50a8e41143500869448f1123bd005e002836f005e00ac016917f006a0c8c95390330042005a01ac00506de00b48bf802f00561c641f480350ba2175c8cb89db096e005a01ad00304160834262800503ae074c91784e925e64c7417183a11ed600d417083f9006f2bac50b80bb142100d60e9802280632afc0948ae6805f27d483393af200500ae002836f09aa00b4466855d005e0c8c015402f800a012c376917f06de1c641f481d7200615ac94781f5041a081c18e8177113a20d408981a9006229b452d8a6914d628a404b804e805b00141b7871908a614841bf8328805300142ae836e804b36441768451069d008625b91968033412401a4017824e465a00ac58d0a02054c21440138f4a0002004c00f0011004611a8aea801b0b0417f400b80660bfc14f4009816a023405580b7017236ec8c880168007023400b40018012000c0ba923500020c2c006810307a648cc91a83bd0e460c2c7ba800b06c90036001800902ea0004406923306161c8c91a83bd001a0d947ba802f03c60b14134820926620064461400da46a002e86285b12255002600680150296000c000800900220054005906100250036008800300020024006801304120054043800b044a0c2c99889fd0a9e04740998633235202ac277852108da00a200cc6311bb5005600880030616000400491eb06921c8c3ab87590a6e18da008c00100060c2c0048013002a280400883230a7e4672008c0130032000400480150d564c7c50080030b6249849ac820904060c2c998801101564dfc52f40158002002400980190416000c1858015064646742a880010a9e150c01440158006000418589fd0bc2153c00480130032082c00a8209040607d499887231b36074c010826b002204d40eb83650aa24ebc1d0860900461eec98380250b8a202c06f4025a5ee0cd401b402189fe023404480ab016e0bfc42385510391006600980010006002439183a7001a3fc49ac8a010d5616c400c931f02ce1bfc2f59067210a0114024804d000e074c19f8104801b004c004800100061c8c18589fd047613fc2a7800d2109006601d89f8802b17cc35993688027000c3d5800900020c2c4fe816b0bee005478c892104d602247708012802b000c3d5800100120c2c4fe85f702d60054998802502663e344bd8018802f0224028401580120004001800b861608ea004c0090002000c391830b13fa13fc0f68041270e1d5a004c00100061c8c1858009002e1094005832306ba0d841db813513fa08c427f854f007211fc0a581d303ce0c8c02485af041e361c055939b0c1a46448a58aeb044d002e01e801700120004001872309fe047c016800b0d160f6a005c0030f5600042a781d30e4600f400b84ff005a1094118830b13fa43440048ff108660454189803f00e6361c8c98021008636cc02992930016155c1b3801511a60502029c0030616002408e805c808700f40018001061627f401f8017232600246c387ab0626153c0e9872309fe00b4212823121a20454021855706ce0054814901704664042021c3130f1d00fe00187ab0626000401e8231127a002408f811d061627f402a8796807b000c000801700120c2c3bf89eb061627f42fd8132805327d403640178006005c0048001007a153c18589fd0a4215444fa8074802f002400080030e460c2c014804906460d741b085bd0a7e14ec09a8543109242142d7854f0aa2005c01f402980520004001830b0086142c1d382f906260024196823109fe153c2a8819500b2074c4fa80c315d602040548de9203e405c814901108ca035445c82b104e6033c6358ab080870024014800100060c2c4fe82310a9e047408f85510f2e48fc01fc9f5057213a4069402980060024000802906161dfc4fe854f023a047c2a885fb050a46a44fa8007088602ac27780d28053005c0004011805200fc18a40098002000c18589fd046200248f5882f065200fc008907b084a27f40f3854f09fe1544032851d20ce001c19f834b119a200c275875305e606e2008c00300020c2c4fe8723002100fe391934b026a059c1e2836480230ca4417854f0aa2419c3c680748013000427f823100060c2c4fe872300123fc40b3934b004a0044183817d00690046212854f0006366c2a8835701564e6c2758890801300042a7823100060c2c4fe802503ce0024107800d807e01342a88074801300042a78003061627f4391860b0c1a17b42a8836b09d206a419f934b119a0ae40bb400180061c8c1858001001205d409283bd246a08440d28365044a04ca004c001000600340048323009210cc391830b023a4e2c1af80391e7a07841e285dd140208448d485bb0b1e20b44c640098006003418580090fe64884001800d00121fcc955830b00021c8c01c85dd127a047c08e87ab00221e4402d80198626464c02b40098002000c391800d08660024115851523ed00260018723000200341858039023a010c02d83a100a617740ca87ab0012006202dc11f20f61a2c1ed851903de4e3a00cc93d2326002c34c8019031d010e391804322510066384831303a645ec00c8b6715e6123463981f902b23eea004c00306161c8c01c85dd023e) (ReplayFast.packedGroup 4 0x840ec8735211a004c982821f000e0094002855d03a6419c71288cd00de006401791970d961d2c28885d52392059401183f90055009685c91f880430054191831d002e00141b78735260a4234833800503ae1574003802711990056002836f002a27d403e93af101a02c405781d7078e157498e4015800a0dbc008801700521cd40128021101a00cc3bd92f3043e0054016403380422034012800506de1cd401481d7004d00be36787c6804f4bcc0164021804a1edc262800506de1cd401481d3005e004418f8f4d023e047428f85210a2a009c382874b20f63ccc48286cb1a66138c575839b006607c401a87950b22477c1d08021006d00d666d913280674bcc0028b39080600b600c8d84804b00141b78735005200bc0088017005a00cc466851d20f600cc466880d000a074c3bd891f043e00540d480248067111422b8749253900b618f8521211a233200cc03326fd0046008831d005a013400b800506de00d41018835003100d6002836f009a1c642899084802300b49d78521000a0dbc2ae81d3065224841a2813b09d2008c0238e3d211242d4008904e805f005c00340198e6a14741fb8018805b00141b78735002e00b4833831d211a157414d402d800a0dbc2ae8735002e00b40eb880d005d00c65758341209d00be00384d5005e))) (q (ReplayFast.packedGroup 3 0x141b7800300121c6c19487030e0239fc00583f3056648f40628dce801739fc110830f0aba203400281d7106e001c3a4801709d200640d8800b05f234cc31c80128017002c1c2800c8033074c01840178e92044200ac3ef1cfe0ca2005d3d723be43dc3598843001500360e1829f01c60032009d1df2276465a008c0b71b9d003e38283fd2479000e4fa8323000a0dbc007801f016e08a428f8e890005003e191831f000a0dbc004871b1242047c1b94009802202d40ba8005016e0f1c00e813b001e222c00f822d0156073c009800506de0044191851f1d120022009c0230a81004600a8323063a00141b78011002e) (q (ReplayFast.packedGroup 2 0x154c002836f0012002c00685eb0bea2654002836f0012002c00685f5063a1c6c001801b227d000e001800506de0024005800d0dfe17ac29287490aba419c00381110e55003618e871b0baa003c1748e7d018a44fa005c00506de000c004871b001a002c80184130836124428980111109003600a80088017) (ReplayFast.packedGroup 0 0x1855f0001000e000869f06d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37147 : (runProg 6 (evenMask 217) (s37147,get4 s37147 0) p37147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h106 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37147 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3608,(R (R Z7381 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z887,Z4704,Z887,Z887⟩,⟨(R u65 Z1703 65),Z5512,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6815,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,Z7547,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z4876 u76 76),Z1088,Z1088⟩,⟨(R Z1922 u102 102),Z5640,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6925,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u76 76),(R Z7742 u28 28),(R u65 Z415 65)⟩,⟨(R Z1234 u84 84),(R Z5135 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5841,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2962 121),Z7068,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4415,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨Z1470,Z5290,Z1470,Z1470⟩,⟨(R Z2342 u125 125),Z6635,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7434 u28 28),(R u65 Z30 65)⟩,⟨Z942,(R (R Z4766 u76 76) u84 84),Z942,Z942⟩,⟨Z1766,Z5551,Z1766,Z1766⟩,⟨Z2629,(R (R Z6854 u52 52) u116 116),Z2629,Z2629⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3859,(R Z7591 u28 28),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1126 u94 94),(R Z4899 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5682,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u63 63),Z6950,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,(R Z4176 u84 84),Z7776,Z493⟩,⟨(R u90 Z1322 90),(R Z5180 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z6021 u52 52) u116 116),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7122,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4478,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R Z2426 u63 63),(R (R Z6729 u52 52) u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3437,Z7259,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7468,(R u65 Z65 65)⟩,⟨Z1023,(R Z4804 u76 76),Z1023,Z1023⟩,⟨Z1813,Z5570,Z1813,Z1813⟩,⟨(R Z2662 u116 116),(R (R Z6881 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3895 u76 76),(R Z7646 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5090 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5702,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2888,(R Z6995 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z547,Z4240,(R (R Z7832 u52 52) u116 116),Z547⟩,⟨Z1367,Z5219,Z1367,Z1367⟩,⟨(R u108 Z2223 108),Z6215,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u62 Z3183 62),(R (R Z7165 u52 52) u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u14 Z774 14),Z4507,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u127 Z1595 127),Z5447,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6757,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3498,Z7296,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,Z7501,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,(R Z4832 u76 76),Z1062,Z1062⟩,⟨Z1851,Z5595,Z1851,Z1851⟩,⟨Z2764,Z6904,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),(R Z4002 u76 76),Z7699,(R u71 Z362 71)⟩,⟨Z1203,(R Z5112 u84 84),Z1203,Z1203⟩,⟨Z2073,Z5812,Z2073,Z2073⟩,⟨(R u57 Z2936 57),(R Z7043 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z644,Z4355,Z644,Z644⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨(R u108 Z2285 108),(R Z6363 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z840 65),Z4642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5486,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,⟨Z3534,Z7332,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3612,Z7387,(R u1 Z16 1)⟩,⟨(R u90 Z907 90),Z4724,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1713 38),Z5516,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2592,Z6824,Z2592,Z2592⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,(R (R Z7559 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1102,(R Z4881 u76 76),Z1102,Z1102⟩,⟨(R u38 Z1928 38),Z5645,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z2809 126),Z6932,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4132 u84 84),(R Z7748 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),(R Z5162 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2123 121),Z5850,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4423,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,Z5296,Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z6679,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7232,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R (R Z7442 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4772 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1776,Z5556,Z1776,Z1776⟩,⟨(R Z2634 u52 52),Z6860,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R (R Z7610 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2855,Z6965,Z2855,Z2855⟩⟩,⟨⟨Z503,(R Z4184 u84 84),(R (R Z7785 u52 52) u116 116),Z503⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5185 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2204,Z6043,Z2204,Z2204⟩,⟨(R u121 Z3060 121),(R (R (R Z7135 u28 28) u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4484,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,Z5427,Z1574,Z1574⟩,⟨Z2431,Z6735,Z2431,Z2431⟩,⟨Z3447,(R (R Z7270 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7476,(R u65 Z69 65)⟩,⟨Z1030,(R Z4813 u76 76),Z1030,Z1030⟩,⟨Z1817,Z5575,Z1817,Z1817⟩,⟨Z2719,Z6888,Z2719,Z2719⟩⟩,⟨⟨Z334,Z3939,Z7661,Z334⟩,⟨(R u71 Z1171 71),(R Z5097 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u38 Z2033 38),Z5793,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7010,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4318,(R (R Z7848 u52 52) u116 116),(R (R Z569 u28 28) u44 44)⟩,⟨Z1372,Z5226,Z1372,Z1372⟩,⟨Z2228,Z6281,Z2228,Z2228⟩,⟨(R u126 Z3207 126),Z7175,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z783,Z4594,Z783,Z783⟩,⟨Z1606,Z5451,Z1606,Z1606⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6762 u52 52) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3505,Z7300,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z161,Z3787,Z7513,Z161⟩,⟨Z1072,(R Z4840 u76 76),Z1072,Z1072⟩,⟨(R u108 Z1859 108),Z5621,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2770 u125 125),Z6909,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4020 u76 76),Z7713,(R u71 Z366 71)⟩,⟨Z1210,(R Z5119 u84 84),Z1210,Z1210⟩,⟨(R Z2077 u102 102),Z5820,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2941 57),Z7050,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4364,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u90 Z1424 90),Z5249,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2310,(R Z6493 u28 28),Z2310,Z2310⟩,⟨Z3328,Z7196,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),Z4658,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R (R Z6791 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R (R Z7341 u52 52) u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z7409 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z917,(R (R Z4755 u76 76) u84 84),Z917,Z917⟩,⟨Z1741,Z5523,Z1741,Z1741⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6839 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z247,Z3833,(R (R Z7576 u52 52) u116 116),Z247⟩,⟨Z1109,(R Z4886 u76 76),Z1109,Z1109⟩,⟨(R u38 Z1940 38),Z5672,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2825,(R Z6936 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R Z4154 u84 84),(R Z7753 u28 28),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5169 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5858,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u57 Z3022 57),Z7079,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4442,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5304,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3424,Z7245,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7447 u28 28),(R u1 Z39 1)⟩,⟨Z969,(R Z4778 u76 76),Z969,Z969⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨Z2652,(R (R Z6867 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z3873,Z7620,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5066 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z5691,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2860 127),Z6976,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z518,Z4204,(R (R Z7810 u52 52) u116 116),Z518⟩,⟨Z1355,Z5208,Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z6103,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7150 u52 52) u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z754,Z4494,Z754,Z754⟩,⟨Z1581,Z5434,Z1581,Z1581⟩,⟨(R u127 Z2439 127),Z6741,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3455,Z7278,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7489,Z88⟩,⟨Z1046,(R Z4819 u76 76),Z1046,Z1046⟩,⟨Z1825,Z5582,Z1825,Z1825⟩,⟨Z2743,Z6893,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3980 u76 76) u84 84),Z7675,(R u7 Z338 7)⟩,⟨Z1182,(R Z5102 u84 84),Z1182,Z1182⟩,⟨(R u38 Z2042 38),Z5800,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2920,(R (R Z7020 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z599,Z4338,Z599,Z599⟩,⟨Z1377,Z5230,Z1377,Z1377⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6309 u28 28),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3256 127),Z7179,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4613,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1630 u64 64),Z5476,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 Z2485 108),Z6767,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3517,Z7308,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3803,(R (R Z7520 u52 52) u116 116),Z165⟩,⟨Z1076,(R Z4844 u76 76),Z1076,Z1076⟩,⟨(R u38 Z1879 38),Z5626,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 Z2777 62),(R (R Z6915 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4024 u76 76),(R (R Z7721 u52 52) u116 116),(R u71 Z370 71)⟩,⟨Z1223,(R Z5124 u84 84),Z1223,Z1223⟩,⟨Z2081,Z5825,Z2081,Z2081⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4386,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1447,Z5253,Z1447,Z1447⟩,⟨(R Z2320 u46 46),(R Z6545 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,Z7203,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z856 65),Z4676,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),Z5497,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z6800,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3578,(R (R Z7351 u52 52) u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7423,(R u65 Z26 65)⟩,⟨Z926,(R (R Z4762 u76 76) u84 84),Z926,Z926⟩,⟨Z1754,Z5527,Z1754,Z1754⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6845 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R Z294 u78 78),Z3840,Z7582,(R Z294 u78 78)⟩,⟨Z1118,(R Z4892 u76 76),Z1118,Z1118⟩,⟨(R (R u38 Z1950 38) u46 46),Z5676,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2831,Z6940,Z2831,Z2831⟩⟩,⟨⟨(R u14 Z451 14),(R Z4166 u84 84),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u14 Z451 14)⟩,⟨(R u121 Z1279 121),(R Z5175 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2169 106),Z5869,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7101,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4456,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5310,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2408,Z6723,Z2408,Z2408⟩,⟨Z3432,(R Z7251 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7455,(R u1 Z45 1)⟩,⟨Z982,(R Z4782 u76 76),Z982,Z982⟩,⟨Z1794,Z5566,Z1794,Z1794⟩,⟨Z2658,Z6873,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3877,(R (R Z7632 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R Z5070 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2868 127),Z6986,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4224,(R (R Z7821 u52 52) u116 116),(R Z541 u76 76)⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2217 108),Z6191,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7158,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z765,Z4502,Z765,Z765⟩,⟨(R u127 Z1588 127),Z5439,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2446 127),Z6747,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3471,(R (R Z7285 u52 52) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,Z7494,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R Z4824 u76 76),Z1053,Z1053⟩,⟨(R (R Z1844 u44 44) u52 52),Z5591,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2755,(R (R Z6899 u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),(R Z3992 u76 76),(R Z7688 u28 28),(R u7 Z342 7)⟩,⟨Z1197,(R Z5108 u84 84),Z1197,Z1197⟩,⟨Z2055,Z5805,Z2055,Z2055⟩,⟨(R (R Z2929 u116 116) u128 128),Z7026,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4348,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1386,Z5235,Z1386,Z1386⟩,⟨(R u108 Z2276 108),Z6331,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7188,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4624,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1638,Z5481,Z1638,Z1638⟩,⟨(R u108 Z2493 108),(R (R Z6777 u52 52) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3809,Z7533,(R Z190 u84 84)⟩,⟨Z1080,(R Z4869 u76 76),Z1080,Z1080⟩,⟨Z1914,Z5634,Z1914,Z1914⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6921,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4034 u76 76),(R Z7734 u28 28),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),(R Z5131 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2097 57),Z5835,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u14 Z664 14),Z4400,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1458,Z5278,Z1458,Z1458⟩,⟨Z2332,(R (R (R Z6561 u28 28) u52 52) u116 116),Z2332,Z2332⟩,⟨Z3353,Z7215,Z3353,Z3353⟩⟩,⟨⟨Z877,Z4684,Z877,Z877⟩,⟨(R u65 Z1695 65),Z5503,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6810,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,Z7364,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7383,(R u1 Z6 1)⟩,⟨(R u90 Z895 90),Z4710,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u65 Z1704 65),Z5513,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),(R (R Z6816 u52 52) u116 116),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R (R Z7550 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1098,(R Z4877 u76 76),Z1098,Z1098⟩,⟨Z1923,Z5641,Z1923,Z1923⟩,⟨(R u126 Z2800 126),Z6926,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u76 76),(R Z7743 u28 28),(R u65 Z418 65)⟩,⟨Z1235,(R Z5136 u84 84),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5844,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2963 121),Z7069,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4416,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1472,Z5292,Z1472,Z1472⟩,⟨(R Z2344 u125 125),(R (R Z6647 u52 52) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7224,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,Z7437,(R u65 Z31 65)⟩,⟨Z943,(R Z4769 u76 76),Z943,Z943⟩,⟨Z1768,Z5552,Z1768,Z1768⟩,⟨Z2631,Z6856,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 Z302 7)⟩,⟨(R Z1127 u94 94),(R Z4901 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z5683,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2852,Z6953,Z2852,Z2852⟩⟩,⟨⟨Z496,(R Z4178 u84 84),(R (R Z7780 u52 52) u116 116),Z496⟩,⟨(R u90 Z1328 90),(R Z5181 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2180 106),(R (R Z6023 u52 52) u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7126 u52 52) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4481,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨Z2428,Z6731,Z2428,Z2428⟩,⟨Z3439,Z7262,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3750,Z7469,(R u65 Z66 65)⟩,⟨Z1025,(R Z4806 u76 76),Z1025,Z1025⟩,⟨Z1814,Z5572,Z1814,Z1814⟩,⟨(R Z2663 u116 116),(R (R Z6883 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3903 u84 84),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5093 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5703,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2894,(R Z6996 u28 28),Z2894,Z2894⟩⟩,⟨⟨Z548,Z4244,Z7834,Z548⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨(R u108 Z2224 108),(R (R Z6227 u52 52) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 Z3188 62),(R (R Z7170 u52 52) u116 116),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z776,Z4508,Z776,Z776⟩,⟨(R u127 Z1597 127),Z5448,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6758,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3500,(R Z7297 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3783,Z7506,Z152⟩,⟨Z1064,(R Z4834 u76 76),Z1064,Z1064⟩,⟨(R u108 Z1853 108),Z5596,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2766 u125 125),Z6905,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4014 u76 76),(R (R Z7703 u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1205,(R Z5113 u84 84),Z1205,Z1205⟩,⟨Z2074,Z5814,Z2074,Z2074⟩,⟨(R u57 Z2938 57),Z7046,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4356,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨(R u108 (R Z2293 u76 76) 108),Z6407,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3321,Z7193,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z843 65),Z4644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5488,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6787,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z7334,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R (R Z7390 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u90 Z908 90),(R (R Z4751 u76 76) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u38 Z1718 38),Z5517,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2593,(R Z6829 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R (R Z7564 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z4883 u76 76),Z1103,Z1103⟩,⟨(R u38 Z1931 38),Z5647,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z2813 126),Z6933,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4136 u84 84),(R Z7749 u28 28),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2125 121),Z5854,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z710 7),Z4424,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1490,Z5299,Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z6685,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z7238 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7443,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z4775 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1777,Z5557,Z1777,Z1777⟩,⟨(R Z2635 u52 52),(R (R Z6861 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3864,Z7612,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5061 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5688,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2856 127),(R (R Z6969 u52 52) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z512,Z4196,Z7786,Z512⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5187 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2207,Z6051,Z2207,Z2207⟩,⟨Z3071,Z7139,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z748 71),Z4486,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1577 u63 63),Z5428,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2433 127),Z6736,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3451,Z7272,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R Z7477 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1032,(R Z4814 u76 76),Z1032,Z1032⟩,⟨Z1818,Z5578,Z1818,Z1818⟩,⟨Z2735,Z6889,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z3942,Z7667,(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5098 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2036,Z5794,Z2036,Z2036⟩,⟨Z2907,Z7011,Z2907,Z2907⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4322,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1373,Z5227,Z1373,Z1373⟩,⟨Z2233,Z6299,Z2233,Z2233⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7176,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z794,Z4596,Z794,Z794⟩,⟨Z1614,Z5452,Z1614,Z1614⟩,⟨(R u108 Z2481 108),Z6764,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3509,Z7301,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z162,Z3789,Z7514,Z162⟩,⟨Z1073,(R Z4841 u76 76),Z1073,Z1073⟩,⟨(R u108 Z1862 108),Z5622,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2771 u125 125),Z6910,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4021 u76 76),(R (R Z7716 u52 52) u116 116),(R u71 Z367 71)⟩,⟨Z1212,(R Z5120 u84 84),Z1212,Z1212⟩,⟨(R Z2078 u102 102),Z5821,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2942 57),(R (R Z7051 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u14 Z653 14),Z4373,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1427,Z5250,Z1427,Z1427⟩,⟨(R Z2316 u46 46),Z6497,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3333,Z7199,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z851 65),Z4660,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1668 1),Z5494,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),Z6794,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R Z7413 u28 28),(R u65 Z22 65)⟩,⟨Z919,(R (R Z4756 u76 76) u84 84),Z919,Z919⟩,⟨(R u106 Z1746 106),Z5524,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6841 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u14 Z261 14),Z3835,(R Z7578 u28 28),(R u14 Z261 14)⟩,⟨Z1112,(R Z4887 u76 76),Z1112,Z1112⟩,⟨(R (R u38 Z1945 38) u46 46),Z5673,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2826,Z6937,Z2826,Z2826⟩⟩,⟨⟨Z436,(R Z4160 u84 84),(R Z7754 u28 28),Z436⟩,⟨(R u121 Z1274 121),(R Z5170 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5860,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u57 Z3032 57),(R (R Z7080 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4446,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5305,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2402,Z6715,Z2402,Z2402⟩,⟨Z3425,(R (R Z7246 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R Z7448 u28 28),(R u1 Z41 1)⟩,⟨Z971,(R Z4779 u76 76),Z971,Z971⟩,⟨Z1790,Z5562,Z1790,Z1790⟩,⟨Z2655,Z6869,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z3874,(R (R Z7621 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5067 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z5693,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2862 127),(R (R Z6980 u52 52) u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z519,Z4206,(R (R Z7815 u52 52) u116 116),Z519⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨(R Z2213 u44 44),Z6107,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7152,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z758,Z4498,Z758,Z758⟩,⟨Z1582,Z5435,Z1582,Z1582⟩,⟨(R u127 Z2441 127),Z6742,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3456,Z7280,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,Z7490,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z4820 u76 76),Z1047,Z1047⟩,⟨Z1831,Z5584,Z1831,Z1831⟩,⟨Z2744,Z6894,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z339 7),(R Z3982 u76 76),(R (R Z7676 u52 52) u116 116),(R u7 Z339 7)⟩,⟨Z1189,(R Z5103 u84 84),Z1189,Z1189⟩,⟨(R u38 Z2044 38),Z5802,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7022,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z602 14),Z4340,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1378,Z5231,Z1378,Z1378⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6311 u28 28),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3257 127),Z7182,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4614,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5477,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2487 108),Z6770,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3519,Z7309,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z166,Z3805,Z7521,Z166⟩,⟨Z1077,(R Z4845 u76 76),Z1077,Z1077⟩,⟨Z1908,Z5630,Z1908,Z1908⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6918,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z386,(R Z4026 u76 76),Z7724,Z386⟩,⟨Z1224,(R Z5125 u84 84),Z1224,Z1224⟩,⟨(R Z2082 u102 102),Z5826,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2946 57),Z7056,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4392,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1450,Z5254,Z1450,Z1450⟩,⟨Z2323,(R Z6547 u28 28),Z2323,Z2323⟩,⟨Z3341,Z7204,Z3341,Z3341⟩⟩,⟨⟨Z859,Z4678,Z859,Z859⟩,⟨(R u65 Z1689 65),Z5499,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),Z6801,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,(R Z7356 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7424 u28 28),(R u65 Z27 65)⟩,⟨Z935,(R (R Z4763 u76 76) u84 84),Z935,Z935⟩,⟨(R u106 Z1758 106),Z5528,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2613,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3841,Z7583,(R (R Z295 u78 78) u102 102)⟩,⟨Z1121,(R Z4894 u76 76),Z1121,Z1121⟩,⟨Z1977,Z5678,Z1977,Z1977⟩,⟨Z2837,(R (R Z6944 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4168 u84 84),(R (R (R Z7766 u28 28) u52 52) u116 116),(R (R Z464 u26 26) u42 42)⟩,⟨(R u121 Z1280 121),(R Z5176 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z5959,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3046 121),(R (R Z7105 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4458,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1515 62),Z5418,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2412,Z6724,Z2412,Z2412⟩,⟨Z3433,(R Z7252 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R (R Z7459 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4799 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1797,Z5567,Z1797,Z1797⟩,⟨Z2659,Z6875,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z3878,(R Z7633 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R Z5071 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5698,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z2869 127),Z6987,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4226,Z7824,(R Z543 u76 76)⟩,⟨(R Z1364 u28 28),Z5215,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2219 108),(R Z6193 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7160,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z769 14),Z4504,(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u127 Z1589 127),Z5441,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2449,Z6748,Z2449,Z2449⟩,⟨Z3472,Z7293,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,Z7495,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R Z4826 u76 76),Z1054,Z1054⟩,⟨Z1845,Z5592,Z1845,Z1845⟩,⟨Z2757,Z6901,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),(R Z3994 u76 76),(R Z7690 u28 28),(R u7 Z343 7)⟩,⟨Z1199,(R Z5109 u84 84),Z1199,Z1199⟩,⟨Z2061,Z5808,Z2061,Z2061⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z7029 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z611,Z4352,Z611,Z611⟩,⟨Z1388,Z5238,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6341 u52 52) u116 116),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7189,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4628,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1640,Z5482,Z1640,Z1640⟩,⟨Z2495,Z6781,Z2495,Z2495⟩,⟨Z3527,Z7324,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3818,Z7540,(R (R Z191 u76 76) u84 84)⟩,⟨Z1081,(R Z4870 u76 76),Z1081,Z1081⟩,⟨(R Z1919 u102 102),Z5636,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2787 62),(R Z6922 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4036 u76 76),(R Z7735 u28 28),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),(R Z5132 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2099 57),Z5838,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2956 121),Z7062,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u14 Z666 14),Z4408,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1461,Z5282,Z1461,Z1461⟩,⟨Z2334,(R (R (R Z6563 u28 28) u52 52) u116 116),Z2334,Z2334⟩,⟨Z3355,Z7216,Z3355,Z3355⟩⟩,⟨⟨Z880,Z4688,Z880,Z880⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6811,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,Z7367,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,Z7385,(R u1 Z7 1)⟩,⟨Z897,Z4712,Z897,Z897⟩,⟨Z1706,Z5514,Z1706,Z1706⟩,⟨Z2585,Z6818,Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,Z7552,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1100,(R Z4879 u76 76),Z1100,Z1100⟩,⟨(R u38 Z1925 38),Z5643,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z2803 126),Z6927,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u84 84),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5158 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5845,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7070,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4421,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨Z1484,Z5293,Z1484,Z1484⟩,⟨(R Z2345 u125 125),Z6653,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R (R Z7225 u52 52) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7438,(R u65 Z32 65)⟩,⟨Z958,(R Z4770 u76 76),Z958,Z958⟩,⟨Z1771,Z5553,Z1771,Z1771⟩,⟨Z2632,Z6857,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z3861,Z7599,(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z5058 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z5684,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2853 127),(R (R Z6957 u52 52) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z499,(R Z4180 u84 84),Z7782,Z499⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5183 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6033,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z3058 121),(R Z7131 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4482,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,Z5425,Z1558,Z1558⟩,⟨Z2429,Z6732,Z2429,Z2429⟩,⟨Z3445,Z7266,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R (R Z7472 u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z1027,(R Z4809 u76 76),Z1027,Z1027⟩,⟨Z1815,Z5573,Z1815,Z1815⟩,⟨(R Z2664 u116 116),Z6884,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3915,Z7654,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5094 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,Z5705,Z2030,Z2030⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z551,Z4248,(R (R Z7835 u52 52) u116 116),Z551⟩,⟨Z1369,Z5222,Z1369,Z1369⟩,⟨(R u108 Z2225 108),Z6269,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u62 Z3192 62),Z7173,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z777,Z4590,Z777,Z777⟩,⟨(R u127 Z1598 127),Z5449,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6759,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7298,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z157,Z3784,(R (R Z7510 u52 52) u116 116),Z157⟩,⟨Z1067,(R Z4835 u76 76),Z1067,Z1067⟩,⟨(R u108 Z1855 108),Z5618,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2767 u125 125),Z6906,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4016 u76 76),(R (R Z7710 u52 52) u116 116),(R u71 Z364 71)⟩,⟨Z1206,(R Z5115 u84 84),Z1206,Z1206⟩,⟨Z2075,Z5817,Z2075,Z2075⟩,⟨(R u57 Z2939 57),Z7047,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4360,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2295,Z6425,Z2295,Z2295⟩,⟨Z3325,Z7194,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),Z4650,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5490,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7399,(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R (R Z4753 u76 76) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1724 38),Z5518,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2596,Z6833,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R (R Z7566 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z4884 u76 76),Z1106,Z1106⟩,⟨(R u38 Z1936 38),Z5648,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 Z2816 126),Z6934,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4138 u84 84),(R Z7751 u28 28),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5165 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2126 121),Z5855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7075,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4434,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5300,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R (R Z6703 u52 52) u116 116),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3413,Z7242,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7444 u28 28),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R Z4776 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1779,Z5559,Z1779,Z1779⟩,⟨(R Z2637 u52 52),Z6863,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R (R Z7616 u52 52) u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5064 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z5689,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,Z6971,Z2857,Z2857⟩⟩,⟨⟨Z514,Z4200,(R (R Z7789 u52 52) u116 116),Z514⟩,⟨Z1341,(R Z5188 u84 84),Z1341,Z1341⟩,⟨Z2209,(R (R Z6093 u52 52) u116 116),Z2209,Z2209⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7146,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4490,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1578 u63 63),Z5429,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2435 127),Z6737,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3452,Z7273,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,Z7478,(R u65 Z71 65)⟩,⟨Z1038,(R Z4817 u76 76),Z1038,Z1038⟩,⟨Z1819,Z5579,Z1819,Z1819⟩,⟨Z2740,(R Z6891 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),Z3947,(R (R Z7671 u52 52) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5099 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,Z5796,Z2038,Z2038⟩,⟨Z2908,(R (R Z7014 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4334,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1375,Z5228,Z1375,Z1375⟩,⟨Z2241,Z6305,Z2241,Z2241⟩,⟨(R u127 Z3254 127),Z7177,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z804,Z4610,Z804,Z804⟩,⟨(R (R Z1628 u28 28) u64 64),Z5474,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2482,Z6765,Z2482,Z2482⟩,⟨Z3512,(R (R Z7305 u52 52) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z163,Z3792,Z7515,Z163⟩,⟨Z1074,(R Z4842 u76 76),Z1074,Z1074⟩,⟨(R Z1867 u116 116),Z5623,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2772,Z6911,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z368 71),(R Z4022 u76 76),Z7718,(R u71 Z368 71)⟩,⟨Z1217,(R Z5121 u84 84),Z1217,Z1217⟩,⟨(R Z2079 u102 102),Z5823,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2943 57),Z7053,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4375,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u90 Z1433 90),Z5251,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2318 u46 46),Z6513,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3335,(R (R Z7200 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z853 65),Z4662,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5495,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z6796 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z7347,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7417,(R u65 Z23 65)⟩,⟨Z922,(R (R Z4759 u76 76) u84 84),Z922,Z922⟩,⟨(R u106 Z1752 106),Z5525,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6842 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u14 Z264 14),Z3837,Z7580,(R u14 Z264 14)⟩,⟨Z1114,(R Z4890 u76 76),Z1114,Z1114⟩,⟨(R (R u38 Z1948 38) u46 46),Z5674,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2828,Z6938,Z2828,Z2828⟩⟩,⟨⟨Z440,(R Z4162 u84 84),(R Z7756 u28 28),Z440⟩,⟨(R u121 Z1276 121),(R Z5172 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5864,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u57 Z3033 57),Z7089,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4450,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1504 62),Z5307,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2405,Z6716,Z2405,Z2405⟩,⟨Z3427,(R Z7248 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7450 u28 28),(R u1 Z43 1)⟩,⟨Z973,(R Z4780 u76 76),Z973,Z973⟩,⟨Z1791,Z5563,Z1791,Z1791⟩,⟨Z2656,Z6871,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R (R Z7625 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5068 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),Z5694,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2865 127),(R Z6982 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z535,Z4208,Z7818,Z535⟩,⟨Z1361,Z5210,Z1361,Z1361⟩,⟨(R Z2214 u44 44),Z6173,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),Z7153,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u14 Z759 14),Z4499,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u127 Z1583 127),Z5437,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2443 127),Z6745,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3458,(R (R Z7281 u52 52) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R Z7491 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z4821 u76 76),Z1049,Z1049⟩,⟨(R (R Z1839 u44 44) u52 52),Z5589,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),(R Z3983 u76 76),Z7677,(R u7 Z340 7)⟩,⟨Z1193,(R Z5106 u84 84),Z1193,Z1193⟩,⟨Z2047,Z5803,Z2047,Z2047⟩,⟨(R (R Z2926 u116 116) u128 128),Z7024,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u14 Z605 14),Z4342,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1379,Z5232,Z1379,Z1379⟩,⟨(R u108 Z2273 108),Z6325,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7185,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z808 u78 78),Z4616,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5478,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2489,Z6773,Z2489,Z2489⟩,⟨Z3521,Z7311,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3806,(R Z7525 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1078,(R Z4846 u76 76),Z1078,Z1078⟩,⟨Z1909,Z5632,Z1909,Z1909⟩,⟨(R u62 Z2781 62),Z6919,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,(R Z4028 u76 76),(R (R Z7725 u52 52) u116 116),Z387⟩,⟨Z1228,(R Z5129 u84 84),Z1228,Z1228⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7058 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4394,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1453,Z5255,Z1453,Z1453⟩,⟨Z2325,(R Z6549 u28 28),Z2325,Z2325⟩,⟨Z3351,Z7209,Z3351,Z3351⟩⟩,⟨⟨Z864,Z4680,Z864,Z864⟩,⟨(R u65 Z1692 65),Z5500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7357 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7428,(R u65 Z28 65)⟩,⟨Z938,(R (R Z4764 u76 76) u84 84),Z938,Z938⟩,⟨(R Z1761 u102 102),Z5529,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2625,(R Z6847 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R Z296 u102 102),Z3854,(R (R Z7586 u52 52) u116 116),(R Z296 u102 102)⟩,⟨(R Z1123 u94 94),(R Z4896 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5680,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u63 63),Z6947,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4170 u84 84),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 Z1316 90),(R Z5178 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6005,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u121 Z3048 121),Z7107,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4462,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5419,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2423,Z6725,Z2423,Z2423⟩,⟨Z3434,(R Z7254 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7462,(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4800 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1799,Z5568,Z1799,Z1799⟩,⟨(R Z2660 u116 116),(R (R Z6876 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3879,Z7637,(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z5088 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5699,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2874,(R (R Z6990 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R Z544 u76 76),Z4228,(R (R Z7825 u52 52) u116 116),(R Z544 u76 76)⟩,⟨(R Z1365 u28 28),Z5216,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2220 108),(R Z6195 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7161 u52 52) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z770 14),Z4505,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u127 Z1592 127),Z5445,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,⟨Z3488,Z7294,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,Z7496,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R Z4830 u76 76),Z1056,Z1056⟩,⟨(R u108 Z1846 108),Z5593,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2758,Z6902,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R Z3996 u76 76),(R Z7691 u28 28),(R u7 Z344 7)⟩,⟨Z1200,(R Z5110 u84 84),Z1200,Z1200⟩,⟨Z2062,Z5809,Z2062,Z2062⟩,⟨(R u57 Z2933 57),Z7037,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z625,Z4353,Z625,Z625⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z6343 u52 52) u116 116),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7190,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u1 Z817 1),Z4636,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,Z5484,Z1649,Z1649⟩,⟨(R u108 Z2498 108),(R Z6783 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3528,Z7326,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3821,(R (R Z7544 u52 52) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1082,(R Z4873 u76 76),Z1082,Z1082⟩,⟨(R Z1920 u102 102),Z5638,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6923,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4038 u76 76),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u1 Z401 1)⟩,⟨Z1232,(R Z5133 u84 84),Z1232,Z1232⟩,⟨(R u57 Z2102 57),Z5839,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2957 121),Z7063,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4412,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1464,Z5283,Z1464,Z1464⟩,⟨Z2336,Z6577,Z2336,Z2336⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z883,Z4696,Z883,Z883⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2556,Z6812,Z2556,Z2556⟩,⟨Z3595,(R (R Z7375 u52 52) u116 116),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R (R Z7386 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),Z4716,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1712,Z5515,Z1712,Z1712⟩,⟨(R Z2586 u52 52),Z6823,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,(R (R Z7555 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1101,(R Z4880 u76 76),Z1101,Z1101⟩,⟨(R u38 Z1927 38),Z5644,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u126 Z2807 126),(R (R Z6930 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4130 u84 84),(R Z7747 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R Z5159 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2121 121),Z5848,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7071,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z705,Z4422,Z705,Z705⟩,⟨Z1485,Z5295,Z1485,Z1485⟩,⟨(R Z2346 u125 125),Z6655,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,Z7227,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,Z7441,(R u65 Z33 65)⟩,⟨Z961,(R Z4771 u76 76),Z961,Z961⟩,⟨Z1773,Z5555,Z1773,Z1773⟩,⟨Z2633,Z6858,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z305 7),Z3862,(R (R Z7603 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5685,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2854,Z6959,Z2854,Z2854⟩⟩,⟨⟨Z500,(R Z4182 u84 84),Z7784,Z500⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5184 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2189,Z6041,Z2189,Z2189⟩,⟨(R u121 Z3059 121),(R Z7132 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4483,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,Z5426,Z1559,Z1559⟩,⟨(R u127 Z2430 127),Z6733,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3446,Z7267,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7474,(R u65 Z68 65)⟩,⟨Z1028,(R Z4811 u76 76),Z1028,Z1028⟩,⟨Z1816,Z5574,Z1816,Z1816⟩,⟨Z2665,Z6887,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z3927,Z7659,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5095 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u38 Z2031 38),Z5789,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7003,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z557,Z4316,(R (R Z7846 u52 52) u116 116),Z557⟩,⟨Z1370,Z5223,Z1370,Z1370⟩,⟨Z2226,Z6271,Z2226,Z2226⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7174,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z778,Z4592,Z778,Z778⟩,⟨Z1600,Z5450,Z1600,Z1600⟩,⟨(R (R Z2479 u44 44) u64 64),Z6761,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,Z7299,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z158,Z3786,(R Z7512 u28 28),Z158⟩,⟨Z1070,(R Z4836 u76 76),Z1070,Z1070⟩,⟨Z1857,Z5619,Z1857,Z1857⟩,⟨(R Z2769 u125 125),(R Z6907 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4018 u76 76),Z7712,(R u71 Z365 71)⟩,⟨Z1207,(R Z5118 u84 84),Z1207,Z1207⟩,⟨Z2076,Z5818,Z2076,Z2076⟩,⟨(R u57 Z2940 57),Z7048,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4362,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u90 Z1421 90),Z5245,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2308,(R (R Z6443 u52 52) u116 116),Z2308,Z2308⟩,⟨Z3326,Z7195,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),Z4654,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨(R u57 Z2515 57),Z6790,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,Z7338,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7405,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z4754 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1740 106),Z5519,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2605,(R (R Z6837 u52 52) u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3831,Z7572,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z4885 u76 76),Z1108,Z1108⟩,⟨(R u38 Z1937 38),Z5650,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2821 u102 102),Z6935,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4142 u84 84),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5166 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2128 121),Z5857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3021 57),Z7076,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4438,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5301,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R (R Z6711 u52 52) u116 116),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3422,Z7243,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z7446 u28 28),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z4777 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1787,Z5560,Z1787,Z1787⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z3868,Z7618,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5065 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5690,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2859 127),(R Z6972 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z515,Z4202,(R (R Z7801 u52 52) u116 116),Z515⟩,⟨Z1353,(R Z5190 u84 84),Z1353,Z1353⟩,⟨(R Z2210 u44 44),(R (R Z6095 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7147,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4492,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1579 u63 63),Z5431,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2437 127),(R Z6738 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3454,(R (R Z7276 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R (R Z7481 u52 52) u116 116),Z87⟩,⟨Z1044,(R Z4818 u76 76),Z1044,Z1044⟩,⟨Z1822,Z5581,Z1822,Z1822⟩,⟨Z2741,Z6892,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3978 u76 76) u84 84),Z7673,(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5100 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u38 Z2041 38),Z5797,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2914,Z7016,Z2914,Z2914⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4336,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6307,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3255 127),(R Z7178 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4612,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5475,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2484,Z6766,Z2484,Z2484⟩,⟨Z3515,Z7307,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z164,Z3801,Z7516,Z164⟩,⟨Z1075,(R Z4843 u76 76),Z1075,Z1075⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨(R u62 Z2774 62),Z6912,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4023 u76 76),Z7720,(R u71 Z369 71)⟩,⟨Z1222,(R Z5123 u84 84),Z1222,Z1222⟩,⟨(R Z2080 u102 102),Z5824,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2944 57),Z7054,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u14 Z655 14),Z4376,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5252,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2319 u46 46),(R (R Z6527 u52 52) u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3337,Z7202,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1674 1),Z5496,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),Z6798,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7350,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7421 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z924,(R (R Z4761 u76 76) u84 84),Z924,Z924⟩,⟨(R u106 Z1753 106),Z5526,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2611 u122 122),(R Z6843 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3839,Z7581,(R u38 (R u14 Z267 14) 38)⟩,⟨Z1115,(R Z4891 u76 76),Z1115,Z1115⟩,⟨(R (R u38 Z1949 38) u46 46),Z5675,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2829,Z6939,Z2829,Z2829⟩⟩,⟨⟨(R u14 Z441 14),(R Z4164 u84 84),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u14 Z441 14)⟩,⟨(R u121 Z1277 121),(R Z5173 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2167 106),Z5866,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3034 57),(R (R Z7093 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4454,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1509 62),Z5308,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2406,Z6719,Z2406,Z2406⟩,⟨Z3428,(R Z7250 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z976,(R Z4781 u76 76),Z976,Z976⟩,⟨Z1792,Z5564,Z1792,Z1792⟩,⟨Z2657,(R (R Z6872 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z3876,(R (R Z7630 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R Z5069 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5695,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2866 127),Z6983,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4220,Z7820,(R Z540 u76 76)⟩,⟨(R Z1362 u28 28),Z5213,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2216 108),Z6175,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7156 u52 52) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u14 Z762 14),Z4500,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u127 Z1586 127),Z5438,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2444 127),(R (R Z6746 u52 52) u116 116),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3469,Z7282,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,Z7493,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z4822 u76 76),Z1051,Z1051⟩,⟨(R (R Z1843 u44 44) u52 52),Z5590,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2749,Z6896,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),(R Z3984 u76 76),(R (R Z7680 u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1195,(R Z5107 u84 84),Z1195,Z1195⟩,⟨Z2050,Z5804,Z2050,Z2050⟩,⟨(R Z2928 u128 128),(R (R Z7025 u52 52) u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u14 Z606 14),Z4344,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1384,Z5233,Z1384,Z1384⟩,⟨(R u108 Z2274 108),Z6327,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7186 u52 52) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z809 u76 76),Z4622,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1637,Z5479,Z1637,Z1637⟩,⟨(R u108 Z2491 108),Z6774,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3522,Z7314,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3808,(R (R (R Z7529 u28 28) u52 52) u116 116),(R Z189 u76 76)⟩,⟨Z1079,(R Z4847 u76 76),Z1079,Z1079⟩,⟨Z1911,Z5633,Z1911,Z1911⟩,⟨(R u62 Z2783 62),Z6920,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4030 u76 76),(R (R Z7732 u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5130 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),Z5833,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z7059,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4396,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1455,Z5256,Z1455,Z1455⟩,⟨Z2330,(R Z6551 u28 28),Z2330,Z2330⟩,⟨Z3352,(R (R Z7213 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z868,Z4682,Z868,Z868⟩,⟨(R u65 Z1694 65),Z5501,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6808 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7359 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z7432 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z940,(R (R Z4765 u76 76) u84 84),Z940,Z940⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2626,Z6850,Z2626,Z2626⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3858,(R Z7590 u28 28),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1124 u94 94),(R Z4898 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5681,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u63 63),Z6948,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R Z4172 u84 84),Z7770,(R u106 (R u90 Z486 90) 106)⟩,⟨(R u90 Z1317 90),(R Z5179 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6007,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7112,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4464,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5422,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R Z2425 u63 63),Z6726,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3436,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R Z7466 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4801 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1805,Z5569,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z6877,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3881,(R (R Z7641 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5089 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5700,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2878,(R Z6993 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z545,Z4232,(R (R Z7830 u52 52) u116 116),Z545⟩,⟨(R Z1366 u28 28),Z5218,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2222 108),Z6213,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u62 Z3181 62),Z7162,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z771 14),Z4506,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u127 Z1594 127),Z5446,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,(R Z6754 u28 28),Z2463,Z2463⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R (R Z7499 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z4831 u76 76),Z1058,Z1058⟩,⟨(R u108 Z1849 108),Z5594,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2761,Z6903,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),(R Z3998 u76 76),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z361 71)⟩,⟨Z1201,(R Z5111 u84 84),Z1201,Z1201⟩,⟨Z2064,Z5811,Z2064,Z2064⟩,⟨(R u57 Z2935 57),Z7038,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z641,Z4354,Z641,Z641⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6345,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3317,Z7191,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),Z4640,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5485,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2504 u128 128),Z6785,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3531,(R (R Z7330 u52 52) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3823,Z7546,Z194⟩,⟨Z1087,(R Z4874 u76 76),Z1087,Z1087⟩,⟨(R Z1921 u102 102),Z5639,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2790 62),Z6924,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4040 u76 76),(R Z7741 u28 28),(R u1 Z405 1)⟩,⟨(R Z1233 u84 84),(R Z5134 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5840,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2961 121),(R (R Z7066 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4413,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1469,Z5289,Z1469,Z1469⟩,⟨Z2339,Z6579,Z2339,Z2339⟩,⟨Z3382,Z7221,Z3382,Z3382⟩⟩,⟨⟨(R Z885 u26 26),Z4700,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1701 65),Z5509,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z6813,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3596,Z7377,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37147 ok37147)
