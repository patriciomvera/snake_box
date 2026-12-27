import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s15656 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822284280641524072506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 7231916403891613597738) (lf 4228259887) (lf 4228259887)) (lf 1777876) (lf 98965375615028)) (node (node (lf 1302663) (lf 1053958869091172436) (lf 1302663) (lf 1302663)) (lf 94905178124558541550665770) (lf 61030076604459) (lf 864776897207730204)) (node (node (lf 837756402579759242) (lf 7674566185375712411656) (lf 837756402579759242) (lf 837756402579759242)) (lf 5973270597) (lf 1941725) (lf 8265006130714777223212)) (node (node (lf 810742502000967812) (lf 7674728321559367811092) (lf 810742502000967812) (lf 810742502000967812)) (lf 8781650092566125297862) (lf 3440993) (lf 98964100300852))) (node (node (node (lf 10000343173) (lf 918839883140268096) (lf 10000343173) (lf 10000343173)) (node (lf 91882494582086001678942224) (lf 8560199085085080240196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15101321423) (lf 9060679734)) (node (node (lf 14026940553) (lf 131949449314394) (lf 14026940553) (lf 14026940553)) (lf 4094074925) (lf 16175177901) (lf 810740295527727144)) (node (node (lf 990878240020267148) (lf 7969759126551875895304) (lf 990878240020267148) (lf 990878240020267148)) (lf 5973352457) (lf 3326223) (lf 1008900880974168108)) (node (node (lf 128104447402149) (lf 7231862349700968775702) (lf 128104447402149) (lf 128104447402149)) (lf 132506252353681) (lf 3457393) (lf 1008908577555300406))) (node (node (node (lf 79174032212100) (lf 1053947873035239488) (lf 79174032212100) (lf 79174032212100)) (lf 3959857203) (lf 1013431976714698912) (lf 9329115238)) (node (node (lf 117110136348821) (lf 720658411603361814) (lf 117110136348821) (lf 117110136348821)) (lf 106115624206496) (lf 1657386792662138960) (lf 1080956277062664232)) (node (node (lf 4362346525) (lf 8191246156226359771144) (lf 4362346525) (lf 4362346525)) (lf 1053954476615417994) (lf 3359035) (lf 98962757828660)) (node (node (lf 6862972516324592599178) (lf 7969849206241004863510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 121510330671253) (lf 3375485) (lf 1053954470104891446))) (node (node (node (lf 112710479126669) (lf 954875279242330188) (lf 112710479126669) (lf 112710479126669)) (lf 4362526773) (lf 66528037642343) (lf 7527082315773431414812)) (node (node (lf 2214780937) (lf 7969660047360073564168) (lf 2214780937) (lf 2214780937)) (lf 55531042086981) (lf 1007715) (lf 94564040228908)) (node (node (lf 2886000675) (lf 6493929530858903093260) (lf 2886000675) (lf 2886000675)) (lf 8707854107422429315212) (lf 3391829) (lf 8855301945472603127860)) (node (node (lf 11068316684945203691532) (lf 7969885240535582031904) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8120901719) (lf 85771236081692) (lf 131948912263222)))) (node (node (node (node (lf 1335429) (lf 8855301948771138011194) (lf 1335429) (lf 1335429)) (node (lf 11879702699) (lf 8560172049193664806954) (lf 11879702699) (lf 11879702699)) (lf 12765696389844703002698) (lf 112159514787894)) (node (node (lf 1695919) (lf 1053965465221333078) (lf 1695919) (lf 1695919)) (lf 105015911211163) (lf 131407546245291) (lf 918820093944234012)) (node (node (lf 10478020867438799962132) (lf 6272640657369000624136) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 7047094343) (lf 16040845503) (lf 8855301941074556616748)) (node (node (lf 783718705347707014) (lf 8560181044298291658772) (lf 783718705347707014) (lf 783718705347707014)) (lf 7583965261) (lf 3391845) (lf 1008905280631341108))) (node (node (node (lf 11074183301) (lf 954868680159297600) (lf 11074183301) (lf 11074183301)) (node (lf 132503030849705) (lf 8781695121958818873412) (lf 132503030849705) (lf 132503030849705)) (lf 1585320401457315920) (lf 105562176946240)) (node (node (lf 1812127763) (lf 1080987063925211232) (lf 1812127763) (lf 1812127763)) (lf 35738356244535) (lf 62129856929895) (lf 954855485616865320)) (node (node (lf 4228112407) (lf 7674638242969750470664) (lf 4228112407) (lf 4228112407)) (lf 12101532535098593296392) (lf 3490077) (lf 1008900882584829996)) (node (node (lf 792726454291169416) (lf 7674593214670058078230) (lf 792726454291169416) (lf 792726454291169416)) (lf 8855446076609906966672) (lf 3359091) (lf 918839882200645686))) (node (node (node (lf 106507) (lf 1008911876493148224) (lf 106507) (lf 106507)) (lf 3557187605) (lf 7181492323) (lf 131950724448368)) (node (node (lf 954862087519248530) (lf 909820591069544490) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953452704) (lf 132507192107241) (lf 810742494550982700)) (node (node (lf 106113677910173) (lf 8560199052099731406856) (lf 106113677910173) (lf 106113677910173)) (lf 44535388921869) (lf 3522875) (lf 98964100005940)) (node (node (lf 8633913991695749628042) (lf 7674728322658879438870) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 52232641470535) (lf 3473789) (lf 116554944118838))) (node (node (node (lf 7526974222789667537028) (lf 1053954471044661324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8120705079) (lf 66528037642341) (lf 810733702887145500)) (node (node (lf 270357) (lf 6124994647185017716744) (lf 270357) (lf 270357)) (lf 954875284410613892) (lf 679987) (lf 1080958476085542956)) (node (node (lf 1351717) (lf 7674521151578461880332) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 3539285) (lf 8265096207105371308084)) (node (node (lf 130303739125925) (lf 7674728330355460833316) (lf 130303739125925) (lf 130303739125925)) (lf 66526963769429) (lf 92368037249064) (lf 123153356161078)))) (node (node (node (node (lf 1204363) (lf 102262635184186) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 7674728336952530599984) (lf 11745452199) (lf 11745452199)) (lf 15101305037) (lf 123154362794038)) (node (node (lf 3288473609) (lf 128650914381910) (lf 3288473609) (lf 3288473609)) (lf 12550750362) (lf 130857723322538) (lf 1008892085149630492)) (node (node (lf 88521223397525) (lf 7305658325498614562824) (lf 88521223397525) (lf 88521223397525)) (lf 7047012361) (lf 3350935) (lf 954857684774584364)) (node (node (lf 3288670247) (lf 7305631311597431685142) (lf 3288670247) (lf 3288670247)) (lf 62128917192721) (lf 3539301) (lf 98964100382772))) (node (node (node (lf 73735) (lf 8634031095177303195712) (lf 73735) (lf 73735)) (node (lf 132503030833321) (lf 8560262136579375169606) (lf 132503030833321) (lf 132503030833321)) (lf 123710025179345) (lf 9060679766)) (node (node (lf 84672462880915) (lf 131949449314404) (lf 84672462880915) (lf 84672462880915)) (lf 12953575599) (lf 132507192090799) (lf 7822338313941447966760)) (node (node (lf 12819112095) (lf 7305793433487435923464) (lf 12819112095) (lf 12819112095)) (lf 58829979639883) (lf 3391789) (lf 1080958476622889004)) (node (node (lf 1044931881915941000) (lf 7231889371298733047830) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6107603027) (lf 3375481) (lf 1008911876090232886))) (node (node (node (lf 1269899) (lf 105559962189888) (lf 1269899) (lf 1269899)) (lf 12148048020) (lf 13134604255219358924836) (lf 6862963500321660567580)) (node (node (lf 5838725143) (lf 7453115184498247565320) (lf 5838725143) (lf 5838725143)) (lf 13624729795) (lf 132507057856689) (lf 810742496966901804)) (node (node (lf 123705863938193) (lf 8781587002582412951560) (lf 123705863938193) (lf 123705863938193)) (lf 1495237412451287052) (lf 3547567) (lf 837768494790950964)) (node (node (lf 26941055131661) (lf 7969885235038023893014) (lf 26941055131661) (lf 26941055131661)) (lf 12617969311018801217558) (lf 9328574471) (lf 123151745466422))) (node (node (node (lf 1187979) (lf 116555078352980) (lf 1187979) (lf 1187979)) (lf 532533) (lf 8121098345) (lf 85769960472604)) (node (node (lf 729121) (lf 7674521149379438624776) (lf 729121) (lf 729121)) (lf 6912925767) (lf 958549) (lf 7822257251347178405932)) (node (node (lf 55528357404677) (lf 6272613637970259607564) (lf 55528357404677) (lf 55528357404677)) (lf 14027448519) (lf 3490135) (lf 954862085102796852)) (node (node (lf 130303739076749) (lf 8560145025396877279270) (lf 130303739076749) (lf 130303739076749)) (lf 8120901717) (lf 94567328563244) (lf 8053882934)))) (node (node (node (node (lf 1597587) (lf 1080966172667330618) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 8560226095687728234544) (lf 16040583343) (lf 16040583343)) (lf 14832738461) (lf 128651921014838)) (node (node (lf 11879456909) (lf 128649974808666) (lf 11879456909) (lf 11879456909)) (lf 4094124061) (lf 16175177963) (lf 85769960849436)) (node (node (lf 121506840682637) (lf 8560036922513145774088) (lf 121506840682637) (lf 121506840682637)) (lf 7047159877) (lf 3383707) (lf 954857687056285740)) (node (node (lf 3288670217) (lf 8560009908611962896406) (lf 3288670217) (lf 3288670217)) (lf 132506252353743) (lf 3441003) (lf 1080962874669400116))) (node (node (node (lf 1122439) (lf 105559827857472) (lf 1122439) (lf 1122439)) (lf 132504104607889) (lf 123709890896033) (lf 123154631426144)) (node (node (lf 5704687637) (lf 675614719150833672) (lf 5704687637) (lf 5704687637)) (lf 864796144299262110) (lf 16040943791) (lf 92365688324136)) (node (node (lf 12819095703) (lf 8191237149027105013768) (lf 12819095703) (lf 12819095703)) (lf 129206375243971) (lf 3309873) (lf 954862082686631988)) (node (node (lf 129204227498147) (lf 7969759134248457289750) (lf 129204227498147) (lf 129204227498147)) (lf 12544308434414017740820) (lf 3473785) (lf 1080969471201902646))) (node (node (node (lf 24740957921293) (lf 105561170165824) (lf 24740957921293) (lf 24740957921293)) (lf 3691405335) (lf 1908841) (lf 774704904525938716)) (node (node (lf 10134634630) (lf 5903624711100845686792) (lf 10134634630) (lf 10134634630)) (lf 5704884293) (lf 1085498367919587504) (lf 864785690750533676)) (node (node (lf 1008894837821505680) (lf 8781695088973470040072) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 130306155323533) (lf 3391821) (lf 864790090541957172)) (node (node (lf 33538393350181) (lf 8560226081394077073430) (lf 33538393350181) (lf 33538393350181)) (lf 66526426882133) (lf 85770967105564) (lf 8053768246))) (node (node (node (lf 1695889) (lf 116556286345300) (lf 1695889) (lf 1695889)) (lf 991285) (lf 16108036264) (lf 837755300651417628)) (node (node (lf 50031738724379) (lf 8781325793804024987656) (lf 50031738724379) (lf 50031738724379)) (lf 13356253318) (lf 1007707) (lf 837764096744439852)) (node (node (lf 99517413531813) (lf 7305586274501646270484) (lf 99517413531813) (lf 99517413531813)) (lf 14966972619) (lf 3473755) (lf 1008905279020679220)) (node (node (lf 1062944631225090188) (lf 7674737338654227218470) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 991321) (lf 98965375074356) (lf 1080992560946430006))))) (node (node (node (node (node (lf 1106053) (lf 864793389076840506) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 7305793452179133595690) (lf 7449485359) (lf 7449485359)) (lf 1835225) (lf 102263909990454)) (node (node (lf 1695879) (lf 1080980466855444564) (lf 1695879) (lf 1695879)) (lf 94905178124558541550665754) (lf 13355992209000575549514) (lf 8633941003393546321948)) (node (node (lf 837755303000948874) (lf 7969714090555602108424) (lf 837755303000948874) (lf 837755303000948874)) (lf 7047012421) (lf 1933532) (lf 864785693166534700)) (node (node (lf 810742502202318980) (lf 7969876226739257507860) (lf 810742502202318980) (lf 810742502202318980)) (lf 1712209) (lf 3490145) (lf 1008905279289163828))) (node (node (node (lf 11074084997) (lf 8265060184905422045248) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491159056) (lf 7969930296323065118788) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15101321375) (lf 9329115190)) (node (node (lf 11879587985) (lf 123153356193888) (lf 11879587985) (lf 11879587985)) (lf 4094074909) (lf 15906480301) (lf 7822230227550390878248)) (node (node (lf 990879889489035404) (lf 8560054936911655288840) (lf 990879889489035404) (lf 990879889489035404)) (lf 7047094281) (lf 3490073) (lf 94564711612460)) (node (node (lf 97318121808009) (lf 7305649325995941199894) (lf 97318121808009) (lf 97318121808009)) (lf 1080987069898670284) (lf 3482023) (lf 102261292744758))) (node (node (node (lf 756683911430455428) (lf 1080969471202115648) (lf 756683911430455428) (lf 756683911430455428)) (lf 3959873587) (lf 1013430876934635680) (lf 128651921129578)) (node (node (lf 117110136283269) (lf 720658412006014998) (lf 117110136283269) (lf 117110136283269)) (lf 12953567408) (lf 1657386792662138928) (lf 92367030616104)) (node (node (lf 6509830173) (lf 8560181037701221892104) (lf 6509830173) (lf 6509830173)) (lf 1053955576127045770) (lf 3391803) (lf 98962892046388)) (node (node (lf 8633859947400709554314) (lf 8560145016600784257046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 120960776315076) (lf 3391869) (lf 112158239719478))) (node (node (node (lf 112711552868493) (lf 112158239834188) (lf 112711552868493) (lf 112711552868493)) (lf 450613) (lf 7584161895) (lf 810733700873879580)) (node (node (lf 270359) (lf 8559955857719852957704) (lf 270359) (lf 270359)) (lf 117111747289283) (lf 1007699) (lf 1008900880973873196)) (node (node (lf 11208532131) (lf 7231799293808627335180) (lf 11208532131) (lf 11208532131)) (lf 8707854109071898083468) (lf 3424597) (lf 864790092555223092)) (node (node (lf 11068316686594672459788) (lf 8560181050895361425440) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 729175) (lf 92368036872232) (lf 8053801014)))) (node (node (node (node (lf 1597573) (lf 864793391090106426) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 8781532978078582079530) (lf 11879702695) (lf 11879702695)) (lf 12765696389844703002650) (lf 116557561364534)) (node (node (lf 7600842271574581133446) (lf 123153356161110) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12752216234) (lf 130307900137643) (lf 954848890963263516)) (node (node (lf 10478020867438799962124) (lf 6494001586253917896712) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 5436399625) (lf 15973728446) (lf 864785694508711980)) (node (node (lf 95668787273862) (lf 5903651740395191353366) (lf 95668787273862) (lf 95668787273862)) (lf 62128917192781) (lf 3424613) (lf 98962892423220))) (node (node (node (lf 13221666949) (lf 8265096213702441074752) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607919) (lf 8560199086184591867974) (lf 132504104607919) (lf 132504104607919)) (lf 1585320401457315872) (lf 112159515148364)) (node (node (lf 10134659219) (lf 131948912361572) (lf 10134659219) (lf 10134659219)) (lf 106115691405487) (lf 62129856929839) (lf 1080956277062287400)) (node (node (lf 6375596055) (lf 7969786148149640167432) (lf 6375596055) (lf 6375596055)) (lf 12101532535098593280008) (lf 3522845) (lf 94566053871660)) (node (node (lf 1044931881915957412) (lf 7969741119849947774998) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1080987069898670224) (lf 3424627) (lf 954868679756480566))) (node (node (node (lf 221195) (lf 8634085138372831739968) (lf 221195) (lf 221195)) (lf 93091568025196665124454420) (lf 13134604255219359170628) (lf 756690502929416220)) (node (node (lf 954862087049461892) (lf 1044953869060997208) (lf 954862087049461892) (lf 954862087049461892)) (lf 5033746499) (lf 132507192074449) (lf 7084360466799689891884)) (node (node (lf 123705863954589) (lf 7969930263337716285448) (lf 123705863954589) (lf 123705863954589)) (lf 42336231399437) (lf 3350935) (lf 7527109350565335220276)) (node (node (lf 1417261) (lf 7969876227838769135638) (lf 1417261) (lf 1417261)) (lf 52232641372183) (lf 3506557) (lf 116555078336566))) (node (node (node (lf 7527046280383705464964) (lf 1080976068808933452) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 450601) (lf 7584161893) (lf 837755296490635292)) (node (node (lf 172041) (lf 7010438362724686807048) (lf 172041) (lf 172041)) (lf 112163408068740) (lf 13651140117477859147826) (lf 94566053494828)) (node (node (lf 55528357404707) (lf 6125012663782550487052) (lf 55528357404707) (lf 55528357404707)) (lf 7449731147) (lf 3359063) (lf 954862083760619572)) (node (node (lf 97318390243469) (lf 7231889380094826070054) (lf 97318390243469) (lf 97318390243469)) (lf 6510288981) (lf 92368037412904) (lf 6845923382)))) (node (node (node (node (lf 1335435) (lf 102261427306554) (lf 1335435) (lf 1335435)) (node (lf 12819226795) (lf 8560172052492199690288) (lf 12819226795) (lf 12819226795)) (lf 15101304989) (lf 123154631229494)) (node (node (lf 5436219409) (lf 131949449314390) (lf 5436219409) (lf 5436219409)) (lf 4362575931) (lf 1071986469458493610) (lf 1008892085283848220)) (node (node (lf 88521223397517) (lf 7453232278088559411208) (lf 88521223397517) (lf 88521223397517)) (lf 5973352517) (lf 3416479) (lf 8265096202707324796972)) (node (node (lf 26940786663433) (lf 7674566193072293806102) (lf 26940786663433) (lf 26940786663433)) (lf 101553901350691461298487312) (lf 3457383) (lf 1080962874132447284))) (node (node (node (lf 188423) (lf 954868682172563520) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 8560289158177139441734) (lf 132504104607917) (lf 132504104607917)) (lf 123710025179297) (lf 9060679770)) (node (node (lf 1220629) (lf 128650914381926) (lf 1220629) (lf 1220629)) (lf 12953575583) (lf 16175194319) (lf 918826689671823400)) (node (node (lf 10671579287) (lf 7453367386077380771848) (lf 10671579287) (lf 10671579287)) (lf 58829979607107) (lf 3457325) (lf 837768490630168628)) (node (node (lf 1400875) (lf 7305676347593705472022) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3408249) (lf 105559827677238))) (node (node (node (lf 1400971) (lf 1053947873035321408) (lf 1400971) (lf 1400971)) (lf 12148048020) (lf 61029942616103) (lf 7084324429206577840156)) (node (node (lf 5838921751) (lf 7674476113383164837896) (lf 5838921751) (lf 5838921751)) (lf 111063963566275) (lf 132507057660081) (lf 8855247897879028072492)) (node (node (lf 123708011454621) (lf 8191327221019652587528) (lf 123708011454621) (lf 123708011454621)) (lf 114912724082885) (lf 3293511) (lf 7527136372163099492404)) (node (node (lf 33538124898341) (lf 8560181045397803286550) (lf 33538124898341) (lf 33538124898341)) (lf 1777753) (lf 9060139019) (lf 6711590966))) (node (node (node (lf 1187975) (lf 116556286312532) (lf 1187975) (lf 1187975)) (lf 8120705077) (lf 7584161833) (lf 7084387479601361141788)) (node (node (lf 729097) (lf 7969669054559328321544) (lf 729097) (lf 729097)) (lf 98531217821735768159698950) (lf 958517) (lf 8264979109117012951084)) (node (node (lf 95119098552483) (lf 7674728317161321299980) (lf 95119098552483) (lf 95119098552483)) (lf 14966989007) (lf 3359067) (lf 1008905279020646452)) (node (node (lf 792728653582860428) (lf 7305793449980110340134) (lf 792728653582860428) (lf 792728653582860428)) (lf 8120967257) (lf 94567060668460) (lf 128649974825014)))) (node (node (node (node (lf 1597603) (lf 102262635282490) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 7674737355146901635140) (lf 1450033) (lf 1450033)) (lf 1008927826794610844) (lf 128652189450294)) (node (node (lf 14026940557) (lf 8053882970) (lf 14026940557) (lf 14026940557)) (lf 4362575925) (lf 15906726093) (lf 85769960865820)) (node (node (lf 720662262378037388) (lf 8781397851398063046664) (lf 720662262378037388) (lf 720662262378037388)) (lf 5973254153) (lf 3162383) (lf 94564040491052)) (node (node (lf 7046832169) (lf 6125057705276382412822) (lf 7046832169) (lf 7046832169)) (lf 132506252353741) (lf 3457387) (lf 918836583665713206))) (node (node (node (lf 1237127) (lf 105561170034752) (lf 1237127) (lf 1237127)) (lf 8855234388183685070992) (lf 123709622460577) (lf 9060679780)) (node (node (lf 99516339626131) (lf 720650715424620552) (lf 99516339626131) (lf 99516339626131)) (lf 1581121) (lf 1080995317913600174) (lf 92367030501416)) (node (node (lf 14966841503) (lf 8560172030501967134728) (lf 14966841503) (lf 14966841503)) (lf 129206509461699) (lf 3326257) (lf 98961818304564)) (node (node (lf 129205167038635) (lf 7453277321781414592534) (lf 129205167038635) (lf 129205167038635)) (lf 12544308436063486509076) (lf 3506553) (lf 105561169854518))) (node (node (node (lf 24740957888517) (lf 8855491103254022799424) (lf 24740957888517) (lf 24740957888517)) (lf 4228309031) (lf 62129454243941) (lf 8855211860285916020764)) (node (node (lf 10604437638) (lf 7231790284410349322248) (lf 10604437638) (lf 10604437638)) (lf 6778626117) (lf 1085498367919390896) (lf 918828887084285996)) (node (node (lf 1008911880453079196) (lf 5682272791614206427148) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 8117504253868195217548) (lf 3490125) (lf 8265006135112823734324)) (node (node (lf 26941055082509) (lf 8560262110191096102934) (lf 26941055082509) (lf 26941055082509)) (lf 5973401685) (lf 85771235541020) (lf 123151745499190))) (node (node (node (lf 1302667) (lf 1008922872817385556) (lf 1302667) (lf 1302667)) (lf 532521) (lf 1908904) (lf 7527136358968959959068)) (node (node (lf 102815008792731) (lf 7969687068957837836296) (lf 102815008792731) (lf 102815008792731)) (lf 13826056326) (lf 1007675) (lf 7527136367765052981292)) (node (node (lf 99517145063557) (lf 7674521155976508391444) (lf 99517145063557) (lf 99517145063557)) (lf 16040714443) (lf 3490139) (lf 98962758123572)) (node (node (lf 1062946280693858444) (lf 7969885243834116915238) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15034163412) (lf 864790088797028359) (lf 128650914381878))))) (node (node (node (node (node (lf 1138821) (lf 8265006138411358617658) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 7674728333653995716650) (lf 3154468903) (lf 3154468903)) (lf 15034163412) (lf 105562176487478)) (node (node (lf 1433759) (lf 123151745499222) (lf 1433759) (lf 1433759)) (lf 94905178124558541550600218) (lf 13355992209000575549482) (lf 8855301932278463594524)) (node (node (lf 837756402512576650) (lf 8191075019440519381000) (lf 837756402512576650) (lf 837756402512576650)) (lf 4765294601) (lf 1958079) (lf 864785693300752428)) (node (node (lf 88858040197222780681601030) (lf 7674737328758622568468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7583965263) (lf 3514795) (lf 1008905279423381556))) (node (node (node (lf 10000375941) (lf 918839885153534016) (lf 10000375941) (lf 10000375941)) (node (lf 97318524526761) (lf 8560226106682844512324) (lf 97318524526761) (lf 97318524526761)) (lf 123160269275294) (lf 102263910498362)) (node (node (lf 14027071633) (lf 123153356210272) (lf 14027071633) (lf 14027071633)) (lf 4094009373) (lf 1080994218401956012) (lf 810740299956912168)) (node (node (lf 2080595991) (lf 8781415865796572561416) (lf 2080595991) (lf 2080595991)) (lf 7047159817) (lf 3375389) (lf 94566053789740)) (node (node (lf 128104984289445) (lf 7231871356900223533078) (lf 128104984289445) (lf 128104984289445)) (lf 1008921229322190992) (lf 3506545) (lf 1053944574500094006))) (node (node (node (lf 92368171745412) (lf 105561170067520) (lf 92368171745412) (lf 92368171745412)) (lf 3959840803) (lf 6913040483) (lf 128652189565034)) (node (node (lf 810733704834072708) (lf 765696606900404250) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953567392) (lf 1657386792661942320) (lf 92367030632488)) (node (node (lf 6509830161) (lf 7674755336560062316552) (lf 6509830161) (lf 6509830161)) (lf 1679437) (lf 3473723) (lf 1053941275965177908)) (node (node (lf 8633913991695816810634) (lf 7305793441184017317910) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 120960776315028) (lf 3416479) (lf 116554004594742))) (node (node (node (lf 112711552966797) (lf 1008918474770874444) (lf 112711552966797) (lf 112711552966797)) (lf 8120623157) (lf 8121032807) (lf 8264952078723155656732)) (node (node (lf 188425) (lf 5682272789415183171592) (lf 188425) (lf 188425)) (lf 117111747289221) (lf 811091) (lf 94564711317548)) (node (node (lf 11476967587) (lf 7305586270103599759372) (lf 11476967587) (lf 11476967587)) (lf 1695823) (lf 3473749) (lf 918833286070501428)) (node (node (lf 97318390292645) (lf 8560262115688654241824) (lf 97318390292645) (lf 97318390292645)) (lf 8120901719) (lf 954855489039663144) (lf 123152013983798)))) (node (node (node (node (lf 1204359) (lf 918836586618650682) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 7674737340853250474026) (lf 12819243183) (lf 12819243183)) (lf 12765696388194831515674) (lf 9060401206)) (node (node (lf 3288473613) (lf 8053882966) (lf 3288473613) (lf 3288473613)) (lf 12752216218) (lf 131407411765419) (lf 85769960734748)) (node (node (lf 10478020865789331144716) (lf 7010510420318724866056) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 7047159879) (lf 3195139) (lf 8265060173910305767468)) (node (node (lf 95668720124038) (lf 6272586621870053474326) (lf 95668720124038) (lf 95668720124038)) (lf 7584096337) (lf 3457381) (lf 1053941275965554740))) (node (node (node (lf 13221798021) (lf 954868680830386240) (lf 13221798021) (lf 13221798021)) (node (lf 106114751766697) (lf 7969930297422576746566) (lf 106114751766697) (lf 106114751766697)) (lf 1585320401054597152) (lf 116557293224020)) (node (node (lf 10403094675) (lf 8053899364) (lf 10403094675) (lf 10403094675)) (lf 106115691405471) (lf 16175194347) (lf 92367030239272)) (node (node (lf 10805829787) (lf 8560081958509419560968) (lf 10805829787) (lf 10805829787)) (lf 1663051) (lf 3162407) (lf 94566053888044)) (node (node (lf 8560081976655523119240) (lf 8560036930209727168534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1080987069898653840) (lf 3506547) (lf 105558888153142))) (node (node (node (lf 614411) (lf 8855446067257749012544) (lf 614411) (lf 614411)) (lf 1482916) (lf 13134604255219359170596) (lf 756690507358601244)) (node (node (lf 954862087519248516) (lf 7231754255613330292744) (lf 954862087519248516) (lf 954862087519248516)) (lf 13356277955) (lf 132507191877809) (lf 7527082324569524437036)) (node (node (lf 123708011454623) (lf 8191291192222633558024) (lf 123708011454623) (lf 123708011454623)) (lf 44535388872717) (lf 3408193) (lf 8264979113515059462196)) (node (node (lf 26941055131685) (lf 8560172038198548529174) (lf 26941055131685) (lf 26941055131685)) (lf 12617996333166656897094) (lf 3539325) (lf 1053958868151468086))) (node (node (node (lf 7527046286980775231620) (lf 1008922871206690900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 8120623145) (lf 8121032805) (lf 864776894657511452)) (node (node (lf 729109) (lf 7231799291609604079624) (lf 729109) (lf 729109)) (lf 116561454579844) (lf 991349) (lf 7084387488397454164012)) (node (node (lf 55528357437477) (lf 6272586616372495335436) (lf 55528357437477) (lf 55528357437477)) (lf 7449862223) (lf 3424599) (lf 954862083894837300)) (node (node (lf 130304007577765) (lf 8560081975002093977638) (lf 130304007577765) (lf 130304007577765)) (lf 8120901717) (lf 92368305848360) (lf 128649974808630)))) (node (node (node (node (lf 1597579) (lf 1080966172667314234) (lf 1597579) (lf 1597579)) (node (lf 16040452267) (lf 7674737344151785357360) (lf 16040452267) (lf 16040452267)) (lf 14832804045) (lf 9060515894)) (node (node (lf 9731940489) (lf 1053965465221333082) (lf 9731940489) (lf 9731940489)) (lf 4094124085) (lf 129758144315562) (lf 8634085118581622439964)) (node (node (lf 88521223348365) (lf 7674593206973476683784) (lf 88521223348365) (lf 88521223348365)) (lf 7047094341) (lf 3482023) (lf 954857685714108460)) (node (node (lf 2751782921) (lf 7969714098252183502870) (lf 2751782921) (lf 2751782921)) (lf 123709085573325) (lf 3359083) (lf 98964100399156))) (node (node (node (lf 319495) (lf 105559156768832) (lf 319495) (lf 319495)) (node (lf 106114751733905) (lf 8560262142076933308496) (lf 106114751733905) (lf 106114751733905)) (lf 123710025113761) (lf 9329115226)) (node (node (lf 3557007381) (lf 131949449314406) (lf 3557007381) (lf 3557007381)) (lf 12819325103) (lf 16175194287) (lf 8633995053186144632872)) (node (node (lf 12819095707) (lf 7674728314962298044424) (lf 12819095707) (lf 12819095707)) (lf 113813212455107) (lf 3522861) (lf 864790088797044788)) (node (node (lf 58827831877675) (lf 7453250300183650320406) (lf 58827831877675) (lf 58827831877675)) (lf 12544308436063486623812) (lf 3424633) (lf 105559961894966))) (node (node (node (lf 1663115) (lf 1080969471202197568) (lf 1663115) (lf 1663115)) (lf 4228309043) (lf 61029808136231) (lf 7527046286976412385308)) (node (node (lf 86871553228934) (lf 7969624018563054534664) (lf 86871553228934) (lf 86871553228934)) (lf 1613893) (lf 132506789224625) (lf 810742498980167724)) (node (node (lf 123708011454609) (lf 8560262102494514708488) (lf 123708011454609) (lf 123708011454609)) (lf 130306155323595) (lf 3457353) (lf 7822284277342989189172)) (node (node (lf 24741897609229) (lf 7674755344256643710998) (lf 24741897609229) (lf 24741897609229)) (lf 53332287348821) (lf 810733698323546119) (lf 6845808694))) (node (node (node (lf 1302673) (lf 116554944168020) (lf 1302673) (lf 1302673)) (lf 434217) (lf 8121032745) (lf 8264979100320919928860)) (node (node (lf 10330573015638220111880) (lf 8191029983444245594120) (lf 10330573015638220111880) (lf 10330573015638220111880)) (lf 113263053914246) (lf 1693419988130267224) (lf 837764095402262572)) (node (node (lf 99517145063587) (lf 8560226075896518934540) (lf 99517145063587) (lf 99517145063587)) (lf 16040730831) (lf 3391835) (lf 98962758090804)) (node (node (lf 1062946280693907620) (lf 7674728331454972461094) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 794713) (lf 94567329103916) (lf 131948912361526)))) (node (node (node (node (lf 7158066364012550996100) (lf 1053944575440011322) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62126769446957) (lf 7969885260326791331908) (lf 62126769446957) (lf 62126769446957)) (lf 1826911) (lf 131950455947318)) (node (node (lf 10805715081) (lf 8053899354) (lf 10805715081) (lf 10805715081)) (lf 4362575917) (lf 15906726061) (lf 1053928082765594652)) (node (node (lf 990879889489084564) (lf 6494019600652427411464) (lf 990879889489084564) (lf 990879889489084564)) (lf 7046995977) (lf 3211535) (lf 1008900880974135340)) (node (node (lf 7046766601) (lf 6272631657866327261206) (lf 7046766601) (lf 7046766601)) (lf 123709085556881) (lf 3506539) (lf 954865381221548086))) (node (node (node (lf 1368199) (lf 1008911876090445888) (lf 1368199) (lf 1368199)) (lf 8855301943827497320592) (lf 1013431976714764496) (lf 9329115236)) (node (node (lf 117110136283283) (lf 720652914045222924) (lf 117110136283283) (lf 117110136283283)) (lf 11806208975238779502624) (lf 1974385) (lf 1008898683561574440)) (node (node (lf 1318945) (lf 7674737322161552801800) (lf 1318945) (lf 1318945)) (lf 927853687049044106) (lf 3424565) (lf 98962086740020)) (node (node (lf 102816082649251) (lf 8781442895090918227990) (lf 102816082649251) (lf 102816082649251)) (lf 121510599237781) (lf 3187075) (lf 112156226453558))) (node (node (node (lf 42334217805837) (lf 1053947873974894656) (lf 42334217805837) (lf 42334217805837)) (lf 4228309015) (lf 66527500755045) (lf 774704905868115996)) (node (node (lf 2214780949) (lf 7305577260705321746440) (lf 2214780949) (lf 2214780949)) (lf 6778691653) (lf 1085498367650955440) (lf 954857684640120876)) (node (node (lf 1008911880453079184) (lf 6051207673089068548108) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8707800064226900869260) (lf 3342673) (lf 864790091213045812)) (node (node (lf 33538124849165) (lf 7453250302382673575962) (lf 33538124849165) (lf 33538124849165)) (lf 66526963769431) (lf 954848891969896476) (lf 6711623734))) (node (node (node (lf 1433739) (lf 116556286427220) (lf 1433739) (lf 1433739)) (lf 991297) (lf 16108036264) (lf 7822284264148849655836)) (node (node (lf 6862900449933387776138) (lf 7231844327605877866504) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 113263053914246) (lf 1007677) (lf 7822284272944942678060)) (node (node (lf 810742502202319010) (lf 7969669061156398088212) (lf 810742502202319010) (lf 810742502202319010)) (lf 14966972615) (lf 3318163) (lf 1053941275965472820)) (node (node (lf 3288719403) (lf 7969930279830390702118) (lf 3288719403) (lf 3288719403)) (lf 15034163412) (lf 954862086109429812) (lf 131949449314358))))) (node (node (node (node (node (lf 1204357) (lf 864793389747929146) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 7969876238833885413418) (lf 7449468967) (lf 7449468967)) (lf 52232909840411) (lf 112159246352438)) (node (node (lf 1695903) (lf 8053801046) (lf 1695903) (lf 1695903)) (lf 94905178115550791936065562) (lf 13355992207350703931434) (lf 864776898415689756)) (node (node (lf 1286173) (lf 8560009900915381501960) (lf 1286173) (lf 1286173)) (lf 5973352519) (lf 1827007) (lf 8633941012189639344172)) (node (node (lf 88859811120685952419553286) (lf 7969885233938512265236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6510223437) (lf 3375461) (lf 8855446060660679245876))) (node (node (node (lf 11074117765) (lf 954868679890862144) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783081) (lf 8560262135479863541828) (lf 106114751783081) (lf 106114751783081)) (lf 1843297) (lf 1053947874981527616)) (node (node (lf 14027202705) (lf 1053965466160939104) (lf 14027202705) (lf 14027202705)) (lf 1564735) (lf 1957999) (lf 864783491727278120)) (node (node (lf 6375596059) (lf 7453277314084833198088) (lf 6375596059) (lf 6375596059)) (lf 12101532535098593296452) (lf 3440925) (lf 8634085127377715462188)) (node (node (lf 128104447385737) (lf 7305658333195195957270) (lf 128104447385737) (lf 128104447385737)) (lf 1080978823360118928) (lf 3539313) (lf 102262634922038))) (node (node (node (lf 1138699) (lf 1008911876358930496) (lf 1138699) (lf 1138699)) (lf 3959840787) (lf 7181475939) (lf 131950456012912)) (node (node (lf 954848892909928580) (lf 972865488294707232) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115624206496) (lf 1657386792259289136) (lf 1080956277599633448)) (node (node (lf 6510092321) (lf 7969903241739952013320) (lf 6510092321) (lf 6510092321)) (lf 44535388921925) (lf 3506491) (lf 1080962874132054068)) (node (node (lf 8633913990596238000266) (lf 7453367393773962166294) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 120960574849172) (lf 3441021) (lf 1008922871206674486))) (node (node (node (lf 6346382602072256233604) (lf 112158239916108) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 532535) (lf 7047274537) (lf 8855247889082935050268)) (node (node (lf 729111) (lf 5903633718300100444168) (lf 729111) (lf 729111)) (lf 116561924366530) (lf 811059) (lf 1053936877918666796)) (node (node (lf 11476983971) (lf 7453160222693544607756) (lf 11476983971) (lf 11476983971)) (lf 7449747535) (lf 3490133) (lf 918833288083767348)) (node (node (lf 97318390292621) (lf 7231871364596804927524) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 92368037167144) (lf 1053965465221333046)))) (node (node (node (node (lf 1597575) (lf 954865383637680186) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 8560226092389193351210) (lf 16040468655) (lf 16040468655)) (lf 15101305045) (lf 9328869430)) (node (node (lf 5435957261) (lf 8053899350) (lf 5435957261) (lf 5435957261)) (lf 104466155389082) (lf 130857723322570) (lf 85769960767516)) (node (node (lf 10478020867438799912972) (lf 7231871349203642138632) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 5973270537) (lf 3318163) (lf 918828890037256236)) (node (node (lf 1384489) (lf 7231844335302459260950) (lf 1384489) (lf 1384489)) (lf 7583965201) (lf 3506533) (lf 1080962874132430900))) (node (node (node (lf 1105927) (lf 954868680964603968) (lf 1105927) (lf 1105927)) (node (lf 97318390276241) (lf 8560226107782356140102) (lf 97318390276241) (lf 97318390276241)) (lf 123710025212065) (lf 116557561659476)) (node (node (lf 10403111059) (lf 128650914381924) (lf 10403111059) (lf 10403111059)) (lf 12953575611) (lf 132507192090831) (lf 864783495485456424)) (node (node (lf 10805829783) (lf 8781442887394336833544) (lf 10805829783) (lf 10805829783)) (lf 58829979623499) (lf 3309863) (lf 1053936878858616876)) (node (node (lf 1044931881915957384) (lf 6494019608349008805910) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5839167571) (lf 3539315) (lf 105559156588598))) (node (node (node (lf 1155211) (lf 1008911877701107776) (lf 1155211) (lf 1155211)) (lf 1482900) (lf 13134604253569890156580) (lf 774704901438930972)) (node (node (lf 5838659603) (lf 7305541231908302716936) (lf 5838659603) (lf 5838659603)) (lf 13624713411) (lf 132507057856721) (lf 7822230229749414133804)) (node (node (lf 106113677893777) (lf 8560226073697495678984) (lf 106113677893777) (lf 106113677893777)) (lf 1495239061920104460) (lf 3522881) (lf 8855274923874838855732)) (node (node (lf 33538393350187) (lf 7674737329858134196246) (lf 33538393350187) (lf 33538393350187)) (lf 12617996333166656897046) (lf 3383707) (lf 116556286296118))) (node (node (node (lf 81605370723245044590002182) (lf 116554944135252) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 991287) (lf 7047258153) (lf 1053928081825644572)) (node (node (lf 270345) (lf 7305586267904576503816) (lf 270345) (lf 270345)) (lf 116561924366468) (lf 958565) (lf 7527109346167288709164)) (node (node (lf 55528894341157) (lf 7674539165976971395084) (lf 55528894341157) (lf 55528894341157)) (lf 14027448523) (lf 3473751) (lf 8634031088580233429044)) (node (node (lf 130304007577741) (lf 7305766428382346068006) (lf 130304007577741) (lf 130304007577741)) (lf 729173) (lf 94567060127788) (lf 131948912345142)))) (node (node (node (node (lf 1335443) (lf 102262635266106) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 8560181059691454447664) (lf 12819226791) (lf 12819226791)) (lf 14832803997) (lf 9328951350)) (node (node (lf 10805715085) (lf 123153356161114) (lf 10805715085) (lf 10805715085)) (lf 4094124077) (lf 130857655943338) (lf 1008892086491807772)) (node (node (lf 121506840682645) (lf 7969741112153366380552) (lf 121506840682645) (lf 121506840682645)) (lf 5436383241) (lf 3514795) (lf 954857685848326188)) (node (node (lf 7046766631) (lf 8191075027137100775446) (lf 7046766631) (lf 7046766631)) (lf 132505178595533) (lf 3391851) (lf 1053941276905127988))) (node (node (node (lf 581639) (lf 1008911876090413120) (lf 581639) (lf 581639)) (node (lf 132504104607913) (lf 8781695132953935151192) (lf 132504104607913) (lf 132504104607913)) (lf 123709890961617) (lf 123154362990688)) (node (node (lf 5704491029) (lf 675614718748180488) (lf 5704491029) (lf 5704491029)) (lf 12819325087) (lf 16040943823) (lf 954855486690852904)) (node (node (lf 14966579355) (lf 7969876220142187741192) (lf 14966579355) (lf 14966579355)) (lf 129206509478091) (lf 3178801) (lf 918833285130797108)) (node (node (lf 129204361732267) (lf 7674611229068567592982) (lf 129204361732267) (lf 129204361732267)) (lf 12544308436063486623764) (lf 3449251) (lf 1053947873035026486))) (node (node (node (lf 1155085) (lf 105561170149440) (lf 1155085) (lf 1155085)) (lf 3691405351) (lf 13208364209916567371846) (lf 7822194192156302082076)) (node (node (lf 86871553228934) (lf 5534689829625983565832) (lf 86871553228934) (lf 86871553228934)) (lf 6778560579) (lf 1085498367919587536) (lf 837764092583657516)) (node (node (lf 864779649745649808) (lf 8781623031379431981064) (lf 864779649745649808) (lf 864779649745649808)) (lf 130306155323589) (lf 3490121) (lf 864790090273521716)) (node (node (lf 33538124898317) (lf 7969930271034297679894) (lf 33538124898317) (lf 33538124898317)) (lf 5973401685) (lf 810733703893778460) (lf 128649974693942))) (node (node (node (lf 1433745) (lf 1053958868151517268) (lf 1433745) (lf 1433745)) (lf 8120606761) (lf 1966313) (lf 8855274910680699322396)) (node (node (lf 1269787) (lf 8559964864919107715080) (lf 1269787) (lf 1269787)) (lf 113263053914246) (lf 1007723) (lf 8855274919476792344620)) (node (node (lf 99517413499043) (lf 5903633724897170210836) (lf 99517413499043) (lf 99517413499043)) (lf 13893198023) (lf 3440987) (lf 98964100268084)) (node (node (lf 1062946280693907596) (lf 7969876236634862157862) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 8120967257) (lf 98965106638900) (lf 8053899318)))) (node (node (node (node (lf 9463472261) (lf 1080966173204283450) (lf 9463472261) (lf 9463472261)) (node (lf 91880723694654925561987088) (lf 8560181070686570725444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 53332690034775) (lf 131950724382774)) (node (node (lf 11879456905) (lf 128650914381914) (lf 11879456905) (lf 11879456905)) (lf 4362575901) (lf 16175177933) (lf 1080949680529866780)) (node (node (lf 990879889489084556) (lf 7674611221371986198536) (lf 990879889489084556) (lf 990879889489084556)) (lf 7047159889) (lf 3293455) (lf 94566053756972)) (node (node (lf 97318121824421) (lf 6493992586751244533782) (lf 97318121824421) (lf 97318121824421)) (lf 132505178579089) (lf 3408241) (lf 102260621656118))) (node (node (node (lf 1630343) (lf 105559827890240) (lf 1630343) (lf 1630343)) (lf 3691421747) (lf 1013431976714764448) (lf 9060679782)) (node (node (lf 99516339626117) (lf 720652914447876108) (lf 99516339626117) (lf 99516339626117)) (lf 106115691323553) (lf 62129856913457) (lf 92365822656552)) (node (node (lf 6509830175) (lf 7969885227341442498568) (lf 6509830175) (lf 6509830175)) (lf 1053955576194228362) (lf 3473717) (lf 1008905279020384308)) (node (node (lf 129205167055019) (lf 7305766419586253045782) (lf 129205167055019) (lf 129205167055019)) (lf 119311307415701) (lf 3219847) (lf 112157031759926))) (node (node (node (lf 95118293082253) (lf 1080969471739166784) (lf 95118293082253) (lf 95118293082253)) (lf 3691307031) (lf 7047274597) (lf 810733698457960476)) (node (node (lf 188437) (lf 7674512142180183867400) (lf 188437) (lf 188437)) (lf 6778560517) (lf 1085497268139327664) (lf 94563771793452)) (node (node (lf 1008911880453062800) (lf 6272568601973985820684) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 8707854109071898132620) (lf 3375445) (lf 8633941016587685855284)) (node (node (lf 11068316686594672508964) (lf 8560181047596826542106) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 6510288983) (lf 85770967646236) (lf 128649974726710))) (node (node (node (lf 1695883) (lf 116556286443604) (lf 1695883) (lf 1695883)) (lf 991273) (lf 16108036264) (lf 864776897073512476)) (node (node (lf 711654513434574986) (lf 7305631303900850290696) (lf 711654513434574986) (lf 711654513434574986)) (lf 5436399685) (lf 208915397509180) (lf 864785692495446060)) (node (node (lf 774711505958748292) (lf 7305793440084505690132) (lf 774711505958748292) (lf 774711505958748292)) (lf 16040714439) (lf 3408225) (lf 1080962874132348980)) (node (node (lf 3288719399) (lf 8560262118987189125158) (lf 3288719399) (lf 3288719399)) (lf 15034163412) (lf 98965107179572) (lf 7527136375461634375738))))))
set_option maxRecDepth 524288 in
private def p15656 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28c1bfc131011507961bf82f4833308240f2819582ca07020c8c191125a06544f64191833606440cc891893ff119451b89ff08aa28c2564c447089d2b1e099808b00a20a424e5c321062e272a065c029019504ce0298213011502be09980af01ad2b160f7809900d5296e1648a5b08852b0e222844c95830ebc1ea83b6957f103c28140cd881e0f0a064c0cd000e032255ec0ad01fd2aee24c8502957315642cc42ef82d20932173c2e700160bba55bc21d071a11ac55ac5ad0a2a131a559c5670b5d2ac62b08589089613941da4aaf846e1362556c5ad0b2a121a555c15305892aa62b183b6954f08dc1644aa58a5613fa0a8c4b50115052e0a8814b01152a8e1f284f4954308cc1644a9f84660b1a292c51b0a490d3e11984da809b0134024834e953b08b4161434f87160d3a542c507051910ae20f8a690aea15fc542842a9537111c2434a99876210321a1c04f012e022a0afc33f06860b3c0af4a978826048a54ac01f00d1083e10784cd06ea12ea549c4a306c103f6056812d022203f20bec24f02f92a4611d8089074d15c61d9857107a12a3e20b85028b9707bc2e54a8d86fe0bf208cc1190a052a2624d849494f312b42494a6389a6140a52fc4150a050ab6156808a94b7083409d8a78947709340664685800e010232dc5190501173e1be82f48b9b133c28145cb86b201aa09cc13914b5060600b824f030115c62b8850c8b930b3417545c5814a05620f8c1f10a0516fe05283a48047008c02045b7804a2a220ffc0210081064e0ff81928b57116453145a38642297a243c4f7090d121627b8484890713dc241444f89de113a179c03705e5061e01a8186849713cc12543bb89e20eea1dcc4f107710ede27883b6850313ec140440d89f21032205c4f908150a1e27d8286850b13ec142428389f60a0a1dac4f10769166e342865a8b170a7451d445189de1142225c4ef08951136277844c8b0b16dc2d5456d8b6e15b22acc5b70b1515462e285588a631714298454f8aa2153a2a4c5510a9114d62a885348a57154429545838b0a160a2bdc5850af515c62c285708acf16142b3455b8b0a156a2abc5850aad14a62c285288b2b168c2cd45938b46164a2aac5a30aa916362d1858c8abb173c2ca454b8a961572000c5bf000113fe2e684fe8b5f172c27f45ad8b9213fa275c5af09d514362d684ea800314340004a7d842612b415781c882c300d40b04a6989f229f2108c0530421294e0298a68868300fc529433d80aa0cf2036c04f00d901ae027806a85f701541a0418d807a06320c4c03d0311062e01e818a8393014c0e441c180a607020e1c0530385071602981c4838f014c0e340db8076036a034c04f00d1019e027806681b300ec06c40d78076035a07fc05101fd03f602880fc8207014408142f9807e0be217ac03f05f50b4616882f4948300f45204a89822a2a2252dc03b14b52a2e24d85028a67168c2994a89812e013c03480671492056206ac03b025e035252bc02314ad0bf601f82fc950f12b428540438046010a53cc0a706e6022a0c9c0310325058610281608a5b014c104808a867f015419f434380aa0d0a0c9c193044614b40b0406f800201bc53c850c8a3b14740374a7d8766107c20545438b8a150a0f5c04f013207ac53e45118a221572542c13d0589145e28b85668aeb17142ba45b58b6e16d228fc51f00dd15862e285609507054c1634a818a820b2253bc01f012a01022a0c09714ed146628c8540808b008c0224a7f86ea022a526c0210089148604a85208a37173c2a042218a3608822d4c4eb09fe29342d4437786ee11322e3c5c709fd29f601380668afb054c164455385b62972290c04f003e019a288c06f0a221482297c52f0afa154a53dc02114ad14e602a836f0115143e287853894ef013c08a8a7694f316fc28e410180a2040252dc0ab01a9060e02981828b7b015452d45978a1e14ba0c2c5c50b2d060e10981c482fb05f4004818282c305840c24537843e146e03785370b7a146a53bc02500cd011601c80448b4300f410b81630311145628a85a0820b0144082458187e60e3423885808a2f145c2dd4a7588ca13d2539c0f9021129c627a84ed0a2616ca28cc5190b83170427f4a6f8856170e2bf85138a26170c27f45ab8b5613aa293c5270ac716dc2b145238a2e148a2a3c57b0b0a151a536c55f0ae7173c2b9456b8b9e15aa29ec5b70a7908e611c822b011529ae1ef80d3079d29a610981c0842308440e1458189ea10a41d6c5b50b6e16021d1c3a300f20eb2533c28d0522014c0b2821303852996157828c94c7298c4a58309127d298e52f894f061a24f2296c52d0b7a14da530c079010e056252fc31f060e250a52ec4ef08a20dde27f858b0b6e171a17ac03f06ee0bd252dc37906852966208835e94af0274020c0390081057e208836282b7057c03a815a813f128c28140438072027c0d1804294ab10e4281435380aa0b3c1a942f7807e0b3417b435386a60dbc19e4a5386e20bd2528c4190a05102627c832f0812293e27f8573149b173c2e04a4b8b6616262e285889493128c523c4110a05291627c832f08191a1614f82a50e11196e342829d0cb5290e27d824305520a4c1404a4182ce08440c64a3f89f2107c1d98408947b0f841f987d0947708740ef44f589da13d251cc389071a2192193c2f1064d) (q (ReplayFast.packedGroup 6 0x123425d481388d2118440948dd85c22b2246cc40f0789235e07688d6919311ac2318471115917b618586088b5717742d545a38bba253c2d189548bbb17b42ee464988e611c43614645812a2a52320c16502fd08461f4865a82cf059c108463d89360ce424746398826178231ac63510560f64427463587aa0f74419416382c606320ddc1bb03e902a647080e512f9012e02580a9024a01ba317c3db07be18ae1f2887a8c4b0a6c311c23f0b51187e20c81228c0700ec30183050616272230bc415078d184e17f894c8c1f0ec41da460b8afe10b22e1c5c3085910de21b85028c13182418b831d145d182650d8323143d180e01d803911da17f617f88f08bb70c242ed45f9899e11fa288c511072517d60da8a428a2f145c27a43258bea28741928a1e8beb0c6c18e8a308be30c14188830f144d17b6187830b062228d2007c08300e60d5c00783a68bc31284281434b928a0d2c46945dd8bba0c841918a308bbb28b41928a2e8bb70c0c49a4363894601941b1400f801e000c24f82ea8ba3174430845d7807e175c185831712fd175e01f803911ba0bfc46d44e7807600e427345d1871a18722bcc30b1389147e007800305d914761d783b48a33039c47344e789ce146407480e311ad146601d84e70072239c06f88d889cf03bc07580e512ed124e04180730756127c1d243a9855e0b1a1b4c03b00720da447880e312010da607780e513250d86043807902b90d7e019812b0a3d0bf613e87b885e705541ce844085d3047c54b80ad02090a162ca8578848f091c2eb80b90bb9091e05b80b50bf9091616e8201888e112a0cfc4130881062616d846d089504ce098813282530b74558411b8a02043608f811d004a01aa085c55b0b1d011e254844909050046251806503ed00160278053045a05e40f94001800218941378602800300145678047000217d42f080110c6a17d414b8acf0bc2090c07c801515aa191200ac41115150046008807d009e004c028862b00ba18d407c818d12d5001602382430002004402a80530bea001431a80150c56042c32281b5065e26d44648adc821700040238243000a005431a85f5009e014408585e1082e048406082630c01042e07c8a790751005620a80151516191200ac4150c6a17d414b804f00a206d428c801501f213cc2f086010182048200ac1b5082a18d414b84fb009e01442d682f30a3214cc15380f90bc2048416180c10436180431e816f03bd001600085f5008e004431784f1021a001400a86450c9218e403f80710756014c1c6811a802b01540298a88800b000408686390bea011c0088055009e127c002835f083218d42f080f915be29e43224005893e18bc2fa807d0026067c09481890bda18bc2fa8015000a004c31e82ed02fe0b74085412987ce127c02a8053155e08042b28595025212543224129894e06d40948484840308041da82dd0c7908061d88634833f17d403e805500a6004c26584930c8a06d40c6862f00fe005400280530c820bf431e82ed05ba282c501845513d5043600085f5008e0044086412988921902085c16d0215046e12181b505e609744db410d8c5618bc31c807f00fa01c40278015000a014c00982e9074a0e1c16c810d140a25cc0c481d103aa28440cf89e8821b0e1c16c89f504be2722085c9a104be279a02dc44509de16a202cc05912d20d1c4b1405986920d2c4e440478c46000600885f102362b6c13785db0c2604a4307860b052e13b427d804f00a203e41d884ff0b8214ac2b9855d1532102c000860900ba256c08680dd021500061b480f90ba20a5c027804700a6014410084110c3e0d8430d81b5066625b44c6851900b2016c09584e7048e0914242800109561472100c41115a504a630780f9081e174414b84ed09f60154027804700a6014427f85350a9209e42fc850305de185c30d81b512da0a1c4ee898d050a077c02c805b048e09141988333040204a40374617852e13ec24c849b0c2e187c30484690aa50d8602a804f002a001424d836094f3126453c4ae185c2112a4b5c95b04be25aa56fc243052e2b5256ec25d05e52b6e567826f0c251436286898b8ace0ed208dc5f113160044137811a955310641af411b884e0a5c27684fb0bb62b6c554860b0b5e159c2c1804f00a22b7c09e8add02352b7e02a804f085a2b7c20c86090c1e0ec456683b5069a0d1c06f896695bf013c028812115bb02cc566860e95b7013c02884170242030413c85f8931717c414b84ed09f6004413784ff0a56183c07c8107084e01ec038805102b2050c08480df13152b66212850a8be309bc2f84ad3893e2b4a1b0c2ed06c114fe2c6853e9597013c029823315952b3e0278051159d2b5e059812095ab06d428c4ad380aa013c1cd835e95a3111c2264acf8826054c08f4acd87d60ec41db496f875e0f6c1db48c5883a102a1d4c6490c7201fc038804f00a218ac1d4896e8a3313ec0298051050e231428c4acb894207da2a2c5950a8925be1c5805d12dd0bce27d829705e513162d68515098929e602a805314f1010e02182c895670eac1af4aa98c160fa43094011802201ec06b4a378a2e0eda4f6c07f00e20eaa496caa90b8d1ade55983b48d6312b426d465b89da13d42d985890a261384226420b8416058c0cf818886d71adc16d86b085e706d432d42cb86d60b2c22a82f29233) (ReplayFast.packedGroup 6 0xebc299c46909ea16cc2c4856115a214c41db40e987d622542778729109e22a414e85130b5a15342998b7f109e03a4394482b87d620ac13e887a907f0a740eb483d853a1b72391c49f14a11c8613787aa87d71c845bd80f707d60fa4137872287d703dc27783eb0b151ebe069883e8e4709f43d78b7d0f59162e3dd87fb0dd61f6458287e287d7099c422883b083e0ec41f5858a8c5f21cc43c862f15311c865bd80f71672099c3e7871384fa1eaa2c5c0d30e46102a0ebc4f70b15042e0eb810a8e1b1c84386883d0e2503a614e826701e203a457d87c6907b1c741ed860e904720f4307882292e715642e545a784c61f72227c23f089d07860b7823f03c1161611f85848b170cbc4b94531816605a412844c5853a167c29885a6839f111c26181cf03b2264c5c541e3865a087414e84ef09fe14d40f180570b1616b42c68ac909020b545c384c48a9f0a8452745318a62153c5bfc21d057a2dfc177858a949f293c5344b8f82de07825c6c4470b512e2e223848494d70b74535489989f213dc44c4b8787060d6a5c1c2dd08d60ec44c54b39970e20a2582ca690af62c6254cc0d3076620fe20f8a690e472ce41e7437986f21092241c83f053a1c8a142ca99050a120a4f5c2af1705237622f8ac28aaf2c142e3432b8b1e155c195460f865e0b8430789eb0aca03dc2ca88dd052118ae170862a971308fc1d985a8970f1eac413856d8766107c2b68a68963313dc58c4b7d87622df45344b8594ca0abc07d8b8385162e040e1816504992e06044821515b12dfe15381b305152df62b1857696ef0a745bb44c5843a0a742624b778b8e158e2b18b77076d2dee533824c96f3293c5b84b778166093a2d2c5830b492dd614e8762964302cc08e4a4394861d82566c0b915991d3e590874e96e709bc39c4b718762102a5b7c3b11489225627c84f711292db614e85c696d711c4538487789f213dc43b4b6987ce1fa25b3c3f310552d9644b83b110f52d865b08b638f120f9c3b84b6187e60fb43b44ab387da1f1a436c04f00aa01c403f8ab28c570ebc35b43d787ae0f9c1fb862f10e50f5e31583ed07ad18ae315886c802701440098b2c87af0f5c4454b5f807200f40d74b5d84de1cf25adc26f0e7d2d6622484a909091df627c84f70ef92d5e3a482670ec52d5623884630f292d4e060824e96a3100c1e1428f80a2014c1474b4f8e4a29a438f4b4b80a2013c090415d82ba047a138c27116952d3615782c4969709e413187ba969313e427b889e968f1f8c3ec87c30ff6107c2044b4589f213dc4204b4389f213dc3ef4b418412070a59fc5c10ae6291259ec2630c412b5e13187e88a7b053c16341e189e6171c2d6853d0a66092c0f0805715ad2c7e09e811c94d713e458f456d8aee15b45354b3b859e0bea59cc56d0aed1236246855a966f044407f4b3585360a843854af595ea21123aec2790eb92cb6148828d0426070a18fca4b09e90c6624f8a5e861b0c7c18c830d1435113e29e855904962cb42274b3384c61f0a598c2610dd52cbe1378734965b0b5405983c6845708ac16143dd87661c421a7c4a1069d09661ee8258965705bc373498b848a262c2c74a3f87620ebc4434259883e28fc2bb856d0b0a09641e74b2984f222ba593c2dd0d6d2c9617086b6876b0f9c16e83b4964703dc590c1b305212c7e1d886b6963b0b845584b0f85422c3a58dc2a102de11b45794b19853a16ba087c05d021d2c3e0b78af2960310445874a9b84e62c5a46ec1b31535156e157828a86a32c042c741dd85c216642ce85590ab623740ee8350962f099436c4b158f22117c3ca4b13846e0b0a57dc4f115f61f4235bc4f10d6d240627885af0ace2402588c23709b508e611c82c8961f0e6c21e4b0d89e2171c2ac8b0b88da0912085c3510216113a584c6c904d21b2a013c02700d925ce17084f10b5e171c4b9855b0ab20d440ea88dc960f09a43644b058ab223724d0c9a10ed12ba65748ae29607117427a4b018ace0eea57fc2610f852bf63a982690e6d0dee1b7837a95f70ebc496451d85c2147257cc4f70a252bde13087ce95eb09843f14af389ee111c1bb4af188ea119435f4aef84d21f7a576c1430cfd0eb61d684f48a8f13b42778790850f151c1434aeb82a6064a574c27304ca1eaa573c2650f5d2b9611681fa95c71d54134873895bf09a439e475d84fa1d7256ec27d0ebd2b6e2b182dd07712b5613287de95a7159c2c74ab9842a142a557c46109e92ab623884f4952b09943dc4a7384c21ff2536c2690e7d290e1348746891b0abc2464a0d954a043a505c567077128161c685c28e9f11243a74a038762188a2d5c1590591168e2d585a293d70ec454c8a6d076927a601682ec86f70dec26d49e78a5a0b0a22bc2f108ad277642b82610fe12716139896c936b04b404549a190f609cc4154675852a0a8c33a474f89ee2ab2333c66705321d3a4c9cab9089925fe2d984f492fb08cc161448d891a142a4bbc2690e8925ce27b8447155925b613287b685d30fa41ea87768327104c174418181560602050c0a103fd024604881928bdb0e0c2f645f1853229ca0ddc49d0375176e18885da864b17c41924919841a24621b1c41906c5172e22d8ac28137026c2e5496b941a2814182891e92d3070c4b1c01701fd25360a9819e920302e44b748e185b6112a246c37b042a))) (q (q (ReplayFast.packedGroup 6 0x44c030819f0842022a0b3c39d072a022a025c04b02ce15ec45141678096059c3868b290f19059e38681670096102613783bb84f21d020b3c04b0e561c343c882a109e613dc0b38a6501ee226c2e0857314d222320b3c04b0e1a27743c8404b82ce012c1dd8279114d0eee1dd804b02ce1ca41508897112a222c1d987e9088e13bc31143cf89ee2cfa1ddc27900950cc616a83c280970cc40b3804b16a62d6a199c2e3078d0cc60b3870d0f11096601682eb003605fa11fc26f0db9059e198816707ee096411f870d07761cec53282af06650eee1378166866703dc215425982ce0fdc0b3870d04b22b72130c27d165d096611f81670e1a2c2427c84ef04b21cd439d829d083e0ecc538840908d2098212cc44709f213bc1348757083e0ecc12c832f15fa1c8c2c08760866309e40b3423f82ce1c3413c8b5c83c309c45ab416783c2059c3868a6501ee08fc07b83cf07660cc211fc7490ada1dda0f0c1670096105c38683bb047e03dc0f0423f966a13e4277844f047e05bc38f83b30665113e27284470662224211fc4f9166a13bc2e3844f0b150786386816707762cd427c804b082e13bc14881b303c2111c11f816f0dd62e2438f41e1966a1cbc0f087fa847f0eec27c804b082e111c59a84ef0b822bcc2ae8485047e2cc4385423f89de13fc29a8b8f03be13a411f84bf168e1eec3918624877713e427787970daa1d8c3bb83bb083e0ecc20487670e462adc3cc41678e3a1c34025889f088e221c3198725082e004c3c0816f0542299415780fb015e0a2c3f181b302ce2e0422781c30b4e16640b2814f090a022c25380d30a16266c1be89a308aa227238ec70d15ea1e02386cb5300951ba641d829d0e3d1b8e422829d0e491b7e0ba817b003918d6088824e8b4f0a2416243bb966a2dd2025c04b0c6a0eec2bdc57b0f0609943f2457b970a09f442343bb8c6a012c1dd8a6501ee03ec2bd89eb07d20abc2d387dd08561f4a2d3c2af0b4e10ac13287748b4f169c3bd457b80960eec532889901ee18d4276871510ea1b7c3b582a10b5e15ec534886e8dbf2e141ddc63500960eec38182690dc90eee31a804b0dbe1d741dd885304d21fb21ddc3e90dc613b427b829d0b8e09a41dd87dc8dc709bc3d946df84de1f2231ac04b10fa1cac31a8791054222bc27b88a309e216bc2b38acd113518d65c2872b115e228c27888571632159c2bd889b111a2b0453480b301ee299c128462f853a2c32177c4ef05de2bca2d4c29d14d5153615e827315bd0af6573875884ab144c2a682bd04aa16a2312ca730f3117ee57f87668b0b09a4374455784d21b9a2a7c2690dc114c613787b687ab0e441ddc3b10ac50e463f087230f790ba617085570a620eea0eec8430e4613d44108b1d0b65075e2bd88c4839f13bc0e785130b822bcc2cf855d098607345c541d391421c8c431410b888e211442f8723104a0cbc17081d703ba121c0e9810a839f073c2cf8589030a2b440e98b8a849309a436e41e384de1c4a0b8c7cf04ce20ca074c4ef0e32220458c857b02d2299c07b8a45081a218420c81e30e46220a025c0e90096225427781710492222438e87730fa2221422382a11405092602580e902e20ba444a84ef07b20ebc1c882650fce1b8c22382a10b52092457d4391809605c45ad82e9912a13bc45387290f122d943f484470542188a074c04b10f61f1c0b882650ed1012e0258a6501f603a417489eb07220f542a782650fad153e27782650dbe2c3c22e87d487ab0fa453280f7055e10ac56a84f704ca1b8415089008723299407b839104de1cea1c8c3e9055e10ac5ae42e981d2012c53280f702e20ba41c883cf84c61f621c8c3af06632d242778331088e1cbc2a7889e86630ccc1508b4f06621baa199c5c70b5e16142bd8a690fc50ba63bb87810e920ba41d787ae81d3012c0b880e904f22dca198c5850aed05c65c2804a81d3299407b862f0f9d012e074804b134205c4198827301d2012c4d0817114da0cc6453888b0f121fa41d7844709ee13bc3124171909e1c0442588370eb605bc31a83eb08ba2122025c04b02e209cc074870d009605c44bb8b070efa0fa414e826914e21cf423481d704c3290c108c72315f905c6025870d01d205c410883d504c21f62108c17109de2d2459a85af0ace2bd41d883b7016609845a487d90b162d1c20f80f708322c7c5374171969213bc36a87770f020ba43cb829d1632107c0eb85670af629bc5b88767158204f407b84191641012e386872701d2012c0b8896d162e07662778b1a82e32d14277875f0e6a1d5c3ac8447075e096419787230ea5012e0258211162d012e5a283e909de1b2c2fd875f0ec21cd43ab8759088e11a41d7841f04b20fac27a8a7106620ccc0e9817102d607642d985b90b6215d40c285150ad6102c5c584c7079e12ac1c8804a8aaf13bc27b8556842305bc1508a9508d20842393c70d01d213bc41d885d0e161d8c1d784f7088e0a842e385850f751c36074870d0fb61c9a367c2730d9d1f6e1398ae28e4f2bdc3b8470d9066209c3aa86fd106218d40b783eb08ba20ba1f5c4f514962b42074c3eb105603a4391883f1046225427783ed0fb60ec42b185c7053a1c343934823909620dc31a8822907f229c44b8729109e20fc43240e987d620ac074827d10991f6e13487da909b212c41b884d0c6a) (ReplayFast.packedGroup 6 0x28aa194c329079b1fe41e884710ff50ca6160861b0c320e843fd832908620f32194c6190c360b043fd83a10652108c1e6c54f0a150ca611582c10fae0f8c3fd85570706036c2ae850b083a1fcc17a87df05e20ecc4f089d1079a03842b78555065115761d082c10c3618642a7c15d07b10f463fc83830ff61f5c1f284f50b721454263821b04560b241ec42c187060e643fc87d70ff61fcc1f1847105e2153c2dc85b10aaa15ac19487df076603941e8420f8582083c285455788da1fb22a7ca750fe5145e0528a7e896705540ae422b8ff608ac1ecc27d0f6d08ae2ab87d70ff60f940a9866f029a05543f9861b0c320f6420e84210fbe2d0c04583b3096608ac3fc44b389da2abc2d985750a26102c14c80f7051a1e921ecc7d70ff60f940a9866f029a05543f983d90c36186428581510ff2118455785b30a0612cc5a18a710a9e0a9415187a50dce1d1453281e901fe02b412844b38ff613b414587a5085f13ec14c851282a312cc0a843d9881e104c21787cd0cde15b42ae80b70af6142c3eb84b30ff60f644b787f30ff2118428b457b8aae15b22bcc179049915b63db827d0ff51576209866f081e1f343ef842f027a186c30c8155029a0574045850b042a1f5c14583db0a4e1e922abc1530cde0abc3d287f30fae1fec2a7c29909f60f942328a708a4f0ec405b83b70a4e17c21f0c46114e1057615982b10115013e028804f02b90c96192893707c2255204ac09500d515360a98aa683c308440f0442b82a62a5a1c8c14f05910c9e2158326824708dc1c8814f154d032e091811f015a032a1d2c07301060e92299c27f0a6309bc35341df836a077a0aec07100f60572253c055094d13fe09d828c89d308240e044c582ca071a25fc26b04eb09d43a440a9815203ac06f88f2896304d408244a7859e0072242c23303f5084e10981c888af0f5436a442b87e62aca20fc92914220c1450a43e1860624fa1c8c4df072213621eac751036a1e5a1e7c4950962070205dc0bb00390e461ba83a486b30dcc1d2427391ee0f2c4a1425584aa09ca19ac06515510c9e5b487ce85df09ec41983e7109d09ee1f68b66833b0e24193419b8336099c13d86ac83371eec13586ae832306440ce819b032e242a15ec41915250ab6056811e82970e1c156405f8296022c02f8192855b0b641f38a2285571274281428585560ab2139c273106509561f8825483c70f3c0f1426187de09820afc15f14b109ce1ed883a83c71c8c0f1415f82be0cd42de41e383c60fe4009427187da0f84388425587c2209a0f1c1e10096104c2818b5300260f4c12a8443087e0d6420e811f024603dc05981e3089e09842058adb0aed09861f1887284ab04f45a9801304c209541f7888084c31c641ed871e84ab2d4c00982550f9e0f6c3ec425583c6113c22384f709de098412a88331106087426284c3095221fa130c44709ee13bc0f1844f04c209561ed889310761ba410e825484c3220c22d887e83c721e41ed888683b327242bc88ec80270f3c0f181d9002609820c4c4470311092622e84690f25084613c826083c709e40ec41dd8826140a0ecc01303c1075e16682f882170e641d08ac680272d4c00940e988be22d2009c3cf002603a408581d703b20a144e2875e83b3042c0ec854d0c1e16a454d821083b30bbc15e860f03b208420ebc0e900262ba4085c10b03ae07745778557076213e42778b7683bb1c8c27784f703ba0ec43078b7704d21b6a0eec4bd0a9e13bc14e8269163209c41c841d790ee0924277829d04d2171c2da8b030f95042e390853102161c8c307826f0f51042e25e846d03b9004e00980e90216075c1398a4283af2a543b0410b802603a40f1810b03ae0a1613482730e89075e13982850da20ec40eb428589ee18ba085c10b0d9e11a410e827309ea16e428a84c309521db20f1c0e90026078c5a28469050a1d7c38382a114e10a16234828505df2c5c365428589de2c3c5c1875883c711a43aa88310dfa05bc1f5410b84e61dba009c0e90096104c00982e881f71b7c126401384fa0a1407d81e30026012c420885b0c4e0ec4234856309ea15dc2d98561076e02cc1288a6701ee2314085428583c60bbc142858504d22e0c37042ef89ee078c1a284ef05de107c14e826907aa171a20fc26f0f710bbe234841f053a0bba20fc53307bb0ec41d78834879f044c02541d783ae1b4a196c4a908ad0ba62528502850b1bfc5c1870884e3159c17441d785ba11ac4c541d384ce1f3a07dc2b701f60a32085c1d702ce18d40cf40e98096044c074804b0826140c25281d3089e0a1425e8b4909de09c4196860f02162c642b383b70166093c2fd432d9066218443f829d065e0f3c07b874e83a72d240e986e310f218ac44342858e321cbc307870e84e3220442e8869053a2c92074c04b01d2044c13841d7856a2ae414541b387620f72074c41f09f203a439187970daa1e540e7879881d3012c074811382a62d32074c72309f2113c07486430be6191c0e7863e81d32dec07d80f700961c8c00980e90e321cbc398872d088e116c254898b050a0b541968113056a0a2c0d982151716142c0eb859c81d31c8c27c824d049e02cc21584f909de0a7449680e8889f0ec41d988728857217c42e81cf10b1107e1a281d39692227c0e98725113a073e22d84a9039d044e209816706b6)) (q (ReplayFast.packedGroup 6 0xf943e741d1941e25d40e88a188ca71bac13186d48ca3029c1d544b3858612cc164463785c20d44570449185ba12422bdc3b1047115b61c584c68997143c1af443f8996055c21f44d989b202dc05a877089bf0e6c26f43e987d2212c0a086948acf199c14a82a30ced14fe33a86650cea0a643a64519814a14fa15cc2b90acd1436184857a843f023410f435d89320d721e1c0a70785121601c856c8667105419943cd84660f32194c49906510bce2508484822b10441794025822a0092096c11102591246278850c879f12641e7411d840e04720e7c4f7039d0606003818084c30fe4130432188da2bc218dc2cd078d0c3e18d8519061e0c1c180893486371244190831b062624f2190ca1b064224c2248c49114390fa60a181470d05025617083e9012918d628a86088c6712845474391846a0e42195c38711c20b6c195462f816e260a315c4f1125913fe2098a5b155503462518a8e819f104c27f406f81a2033c037453f86ea0862266c79704de1d12248c4911459113626583a708790a2e2928a410515092e226853f04950f0e1ba84cc839b10541e1405780ae07344af424b84820a5412545f18352149610b818c855303e414c8141055217c429282828c4f034c460462589362942275c44509d5186e30d86530526194230dc29d052e19ca1a4c935069224ca1b5c059138d076e30d836b0d65015e02b81cd133a076c4d746238012005c063436b85b20daa30dc2dd06d515b604e8132867b0dbc19e44e18b8e13842254335853215b2096c0ad0259009604b802500d103a646480e908da119445540e9919222c446480e8863f0cd4236831e8c23006c0e081c7042a18f2307c017000e05fa304c38b098112d624f8a46845308a425a45ff894208cc26f42e585ca185a2fdc4a303f5031600c800b0189170e34f80b50f3117062e0897b01d623c22e0c0df01ca237a1bcc13706f116f62de899701ca24122dec0ef01c623d2248c519062e24fa096c12d01fd088645e88bf141907f602481fd03a208820eac49103a916c620b8b508b53100c1e2437f845a0b2219ac46d08a1037614e80dc81e704b412780ad166d039e2518334815302a407380f311ad086610c837e8b4f10c421244cd899a0eaa2cec08700ea0eaa2ccc40f078d162e00580408a33146449b830b1445146617f8305129500a601480c68317162c0c541d583aa240c072899483ab03cc28c41cd8b3207540e689608b3325740e8899e8b17058c0d8458581de03944c74581852204d4145457b86160bfc49d4577862a28b22bac0c1082e2d2a2b7c38b085915b655285f08003158c00040058ac60014000431188b20c4430442b9855e08b4000407b80fa01ec00082b88ad72424240891a8acf0a3c54e80008ac7014402982908abb038c47f4557863e08021f6c46d07d9153e15285128a9711b442a4547866e123a29dcacb00010926124878b08c21e3a136c73904da1a8a13bc2770d5114be1a7804a89ff054c21f44d98d1602e433444b5896a13621bdc12d14c9011e254837b008d08be11781fa865b0abc1614281854e0a020efc29703bd0256558897e80db00940364037826e13fa019c463065900c60188033006e23ba00fc01f01290fb658583ed063d00ae01583c28a4f105c1e344f3911e0f6c43f437186e20bd2265c43d014a10fa239c4730d8611ac363447388e611bc458449181c603bc07888f2843f07440fe821e88ab140c1ab8a63014e0e9a214c075010e0e9a20ec00708390a0e1218282883b006417542c184be0b02205c693028e1a02203c0db01b201d4342436786da0d9c21443d194ee06a21e6c4a103e902ae05580d8850b0a144f3828a876f11a432d43a9813a05621bdc34709810d761bd84af091d0d6e27d81430532170a1a2c54b0a750cfe25684d8865312b424842cb859617dc165826f0bfd0b2e13c8b3c858309744f742bd860a289214dcb3d0bfd09ce31b826f0c2108e651b84f48457128411984d8833f019415e419389e6151a06ac0ab01a9061e1ae850106b5047622a82cb0a5e061a06ec4ef0a25017e11580dd04e604743d2829905260a5c33787b70dce104c0cf8503084610840c9805f03de0ac4163411d845603743ef87fb068a19bc209819f088610741e987d7076604743e682790e8a158c28185770582102c07b833e823b08ac06e87df068a19bc0cf87d70766104c22183d30842108c20e82730ff608e42bb840b01ee0474060874505360ca21a2c27304560a7c1a2427384561fec139827d068b2d343db433f823a047c0128ac504fa0ea43db432994ca1eda160c4a300261fb2139c22b01ba1fec3d282730f9a103c2208443084610841e9823909f613b42e342398c3618642da827d155a1edc11c87f884e71f7c3eb87a504e610741d787fb07e213ec276822b06520edc05980b70cde104c160811c8653159c3d284fb0ff613b42d74273875e1fec1f884fb09da0374115819f04e619ba02fc61b0c321e9414c82970cde017c37342c181ee2de2139c0b7125903860a0852681bb03743e087d707361fe41ce8395070608ac30d86190ff611c455185b90a2a131c10d856d02ba0b1a06ec2c1068a186c30c87d7079a0e8419481510996108c3f982f505e21f5c11587fb0aae28cc4f1833f015e274c07080dd04e607fc4c4433f9466277c3ef833f080e) (ReplayFast.packedGroup 6 0x5fa003c00700d50e2614e86f2803b030c00e43858732022a1c1c29f0c3500ae01583c48207295c55340ad815a040a00ec0bd00390da60b485fa86972d841328326869305541a3c23505910d0e05680c685df127c26f429b84d20bba067c153159e0a6c0674287848606d4143422180ba0882040c4ad09322a1c040828c850f0cbc1d980f9050e1032172c633082e1b0a058c0b105ca007206fc0e501be238a097c12f01b50cfe03c808702ad0b7e02c80e5006700cc1a58347069a234203dc07b02b90b5e25d850a8597255407289da81e70abc14782c70a7a05240a88ad90a160dcc1ae852e80a30abc14680f31699000e00180508583000c25942bf8006146214dc00309fd0a1600185388433000c10c415d80060572139c0030a2d096e001828482a3000c0a842578006129a0b3c00302cd042e001810a8267000c0994247800614b20fcc0031231077e00183428117000c045401d800600720d2c1a509b5004e20986391576004a0d4c46902d72c744bf40ef81de2b4207dc4a300ca07e2077c1df0b2102ee21a82c68137000c07d408395c22b4c28e408186f2123a039c499067d00fe2d286088077034c4614039800602fc05d403386922332017c30513e9003e2248032801b23dc07789988007000c23a802f0072054c0b5803e800700bc01c8475007e105c2818153048e003c0d4822d046e020c0408073001a000c1d3809b08aa126c08f8629020a078c2044039801e020c23a81a9046e194401f8247005e00ec01c827904de17dc2e880c10b8105ae01d803903aa139c1df8256807f003c23a81a9046e020c01f803902d600bc23a8153007600e420081d4848f00bc23a803b00720a6c12d80c1048e10040a981d484b700bc23a803b007202a427381530805095e2bb803f00720da42d582ff062e1572123c00f08ea06a411b8083007e00e40b5c6510d8d03d61f983b6805f00bc165406f84f21332017c02f049d00f607280e3120d00be01e800d0006031c0d48475001e08b411b821b007600e413785d90bde183430e83e500de07541de802f054a00ec01c80f501de22e45b5402f835211d401c826f0c1a0f94007822d0bde0a94276803f01ca038c47f88bb079629bc139802f0a0501be01e826f0c1a0f940078475035208dc30e800d0006031c039821b010204f40ac840f0a0603d4017c26f0c1a0f940078475035208dc30e822d0bde174c10d802f08e22ab42d985b90b12145426384c307120e3c1c28607002a1864302861507d612ac16b82df02d601ba07ac0b3155a091c2dd852301e9091e01f803b08e22ab42dc8515098e0e0c18585ab077e274201ec00d0006031c0d48475001e08b401f803d007617cc2ef86310c420a9406984c107c6103c2818247057e095c160825b13561aa44d342c184ae00ec16086a91381095e01e803b007217b4474424788ea034c00781a9046e020c039803f007a00ec01c81d5077e1a542d58585074e10c407780150b7a23a447788b9116e190c31d83c904ae2e320d4c6af0bc504a62718238801f06a40948475001e0b245af84390b9a11da094c1a90252124c52f83a4825309cc0078b5f08b211d40d48383010601cc123863b0c5a0eac1f38aa7025204f4305424796be09cc22c84750706020c03983ab154e04f41f983ad0859003e23a81a907061abc2f5800f04e6124c1d283f314be0b242f285e7027a0ec4216857f0ac20ed42f4400f8d5e06a42f5800f08ea17e452a82c8801f11d401f80390592295421d800f07f20c920d4c6af048e101428f81a9049e0a6a0d4c40f0bae0fe40d4451f8d5e147c2f1c5eb0baf09bc2f1451f8a3e091c318863f077e16ac06986208b5700fc01d80390c06076435189ce8a3f0fe41238405081e06a601e8039035205a428181af08b20fae1378615063e0fac16d86190936181a0d4c03d007206a2202c405007600e420180a8880b09cc12386af08ea020403984050bd60a6c0608159154e0da41c6864689830204039803b00720b2c060815909811016123840504de09e42fb440588ea020403980c10b55091e1238475001a000c365857d018d091e123803b00721014054424788ea15f412782470a3e175a365c03f00721b1e28f8405061d175e01f80390bae26144c0830511bd17b612d85ec8d5f09ac35746c39576012a360c49f0a051abe13f86208d5300ec182830b01d61a541df800f12f51a8e18b88ee8d2b00fc01d80390aee10ec0ec466789f2171a2fdc0650bf518a6060852688eb18a423a463f807e00ec01c86310c7e0f8c178893f0c9303944e8462984fa099c31042c1807e00f401d82c08c0b1854100861885830b044df45ed807a00ec01c890d04be23aa2c2c03f007600e44738305132115de01d80390b0a23b407188fc84bb097412d89ac8a6b103c21e450d8cce27c223ac4750c51130620181d488eb09bc302446f89521302233c47508ce11bc45644758d86117c36242bd88ea253c15e8a2e88eb17b4286894280a301444da409d813a0b220efc53503bd11ce239846d0c9211d43604303860615da349ca2714620bfc51a468589de13c443e4683876620a21b5c9af137a12044dd405980b20dac4b3834d13a91a0614c82950cd119de1d084da8ceb29040d4467382f2094a337ca2914121204510466784be270a332c66507b60fc43ec46658f8a)))) (q (q (ReplayFast.packedGroup 6 0x100c1e581c1078a03a423b85ab12aa075c2ee41c18806067423e85c503ae11f41e583210c1e168c2ce80d70595047608e81c101ca275a0f4c3bf02f9067612680210b5a148c01085ad081e05a42bc847906422afc52481f103d207b416185a103220c7c0ce84390595067623c819105860b24098843b06fa107406b819c86fb11e428b82d105790c7e1fc837c833b075c16a847906420f4c29884ab155a16e418f85550d721afc0ce86b28a2f0b24010840f078e033406a847903220c8421d85a9057a079428b45ad82ee16b411984a1154225f4098858d14c205640ef80a503ee29f426d45ad82ee00842bc8479080617140eb85a30746128c2d645c5864216aa2d6c41505c621b41f845ab8796164a29cc3c105c621b400e45178a7219bc18b80e513b10f2e1fc8516823b24fc479895712a6251c1e5825f02390c2e24e8ae485db0b445468496850b0e9c1ba8285092d08560f2849683830c2c324414b947221ac441814b1151054624c82c3026216b435841039272184c4a04045842a0702014ca2714460c8c49b4021849a00840148103008900a62d5802902a2100401082ed162608dc2e284dd03ca168a2e2c131014a05642dec39900f5115654685a285db11540a8c0290b5608ac01040c782aa0542014c401004200a42d5851f058604c42e285bd02f60bb424f80a905ce031c00c85d185f20c3a176c0210a3e2c440f280a9018e0064176830e8b7b16f422a45c5899e16b22dec17908f516b652a85c48053008411b82330a3e100401480a88b5700845538aa108a908ae565822a89a7134c21b456b9396275a103c91713ee0c5c4fe4205840a081c492403d922e27ec18589fc801b00f4006402f805e15aa2d4c2df0d69082e10585a1058516964f280e313b5164e5138955064a0c5c1b88a348017006400580c68b230c5c1a08a348b1b01dc0428158804311dc2c6825314761004130851f004216122c6c58d0087295c021458d8a3e098420084770b0b03a416545778a5e15d621d82c88ad7245448782ff122112064978481123900be0178317061627ca017c02f13f1158646688d305fe233a2aec2f5061d153e2b58912862306bc29282c2857b0c4415e454181ca0764182c317060a273a20fc5f10585087e4b5841f043e234a29ec951128a120448f45399292248c240895886fb0f8c35d42f7887a168c1be82f68a631aec356853101a6274a298c6bb05e21b12297c0a7152114b601180410186094a293c3bf049d145e1fa83e311150f161d189ed039b10540e683c505c602f404d44f1949a0114129424590e6034c3e740b7816e0b741a8824489cb1a2c43d880f02860a644638a048923222c0a1868c889706d438c4387870e21aa223c4f7088e12421c6c4f10b5a163416e844b09ca1ada1adc38d06b5138605b84c788b6111431b44b387ca20d20afc39b02be2c02253c83d0f550e762a08067073a110a1f6c79d0f421e8c04a879a87bb1ce439f80950e6d0e262d985b50b12138212bc25705260e221ecc3dd098d0cc6223833108950d8e27b854e85230a442c08abc84af129c380400f87f209f4137800f04fe1a9a118c36304ae039a100c293053a1bba0fdc6fb052e1ffa007c00f04de0f62007c2010862084427a85b90b2616cc2c485b5096607ec27b84ed001e08c43898b0b16da1b92007c00f07da1c4a118c179094208c40fa44b384d208021e8c29f053a195a100c43109ea16cc2c48431042209bc3da824d02d22b0c3d941fb842209bc28b8417086213d42dc85930b66162427680c10a4e0f1416a84030966017c10087b3001e14b4372829d0a2507d60fa81fb14820f42296c4170182148c2d44517886213d42d984ed04de14b413e87b70a2e2be2296c5790421148e2508abe801f1fbc3f587ed001e1f4a233c52302822bb4423407b855e01ea190c32108cd13ce276868489c313bc270433589f60cd20fec08d03f9096e2b1825a89d713bc275438f871e13ca291c67f028e1a4228fc0ab049d147628e86fd052e200228ec29d05261bc228cc715053a20b2273c4e704de145e33682a50db113fe37e82a50cf9139e14e829f04d2193a117c22f0cf60a9437d422f853a0a7c32a40638946018c11744e38aea11d4171862889bf03041e244c78d06209a261c25504d21992215c22d03610ab60a98413055a10aa138c271053a0952260c81908ba2052259c4f700bd0d8613c873e824308f40c5400382420d8400144ab84de09fc3554439815623621f3c4390d910f2623484088317062c0d7438387920e0a1dac26f076a117425543a5874a0f9c33f44ab84de09f43da4217853e0a943824163846e06c40d78163042e0b0a253c2971009124e2498297052a1b22249c6d705421cca23ac24d02ea00e4127446584de09f43364455849a093c014c60f005110e615082a50cbd10c6232846d085b09bc3f5440d8946297a17ec26f05f9102e137840584f21d1a188c3110bb624c418a893c87e709f429843eb84de0faa1f8c01d049d0fae13c86a087cf0a943814327864e0a4c14e86f6864f1c2414b880885370a6c19343c985260a7437a43b584fa1eca1d9c22d0af90eae19f8440857f0504205422b845617fc15f897c873f0e7c1cb808a874b0a7414f8658871f0fc41f2887087071c0c14b880682ff186c1c18299054a1bb2035c01b0016) (q (ReplayFast.packedGroup 6 0x65e5a9824f049a05a417e80b304fa09ec1db819081eb0004273827d000203d20c8c855107220b41d78471047103d6126816905fa09bc3d880f50f6504760a381410d2d030e061811d0e150606596818115790476061811c815f02bc343402b881e033401585c8830302140e1858082fb21740e7870a81bb1c5c06e882e82ef0c9c234838281c321f444d88170d32038442b414b882a2a2a094c14b01f2288a093c129024d05862e7837107560bd20afc7f104ce215a0a8c2670f8504e640b81b50e5504ae235815b07ae0e342724129852e0a7440541278df20a4c38541259102112c407404580360064022817904620f0c2fd404188ea18440204123840207ea07ec30f034e03f208ec29f0cb903f608e830d01fa28941838a1e823b1a4c1818a230612287207ec313060228ba07cc0f901fa21f2088c6450ce9040e46e8ac91165011624d8a89008a123a07ec2d905ba219a07cc2db05ba218206bc1a509ad03562cd83a5045e06a41e884fe819f060406c40c3854a0a7434340af8286050442740a98ffa099c42f409d8302035a04dc7fd01a6224a033c08500ce11dc0c5409181221a22049c2e30135024640687c310c60aa4412408f89de0dda046c0a103a901ae24c83cf091d019e04280750479017e057813905190166232867104ce1a1a02ac68b101e1c644308879048a017407c895a80a313e427d88108093172c451404394e20edc27c812910e9010619c8a88807b1184234842c806b08fc11c83af03661c6a002c00511ed00a61f783f90d15000600080290086094a000c029000202fc53d8a4d068e0102014c029000210042938628805f275c4e588f28053000406783cb0a3e00bc0148584805f11dc014c029005e149c200402f800200bc26f80290d820b9a017c0290002105c20c82e6805300f40148001080203041e340298092093401e8001006a18a41308503093e00c41b881630052082c03581db040e065c0174049806a00043148261064900d61278049007a000431480cf07ae140c26882c902922aec12685e1009613142e681110b6e035423d84bd031e068417a820706ca00d409280e50ad5012601e85cd061d00f6000841708260ff40008413083214040248123009200c401e8001082e104c1eb850100d607b2024c00100922a9c08b805080930124028c51f0151012601e8001022e0b2455084d500d6174201ec00104a6147c08b81d4806704b455e8429088500be51383250b222552016c15d041d008624b84a4800b276418b89cc80030084000852d09e208d404e4001800200b40028aa7046e0542002c24d005a11dc0ba831100a200b4010800108ee00bc1138235000a05d41f882cd05c6066401985270b4500ce2148284805f093423b802d02ea0c44016817508ee00040108235005e015416883f106760ce41d382bc805f00b40ba847700660004010800507e20b4c017805109d100ce0bc842a805f0b4410a402d849a0004010802d157600bc1e0824e806308ac550402f805a00840008499157e0c82016c001004211fc0178031005a07a412c847300d6190400a849b092a0bb41e58353006500c623f802f005a0004018824e806717744aa402f88fe008428f800108e600cc03581f1002a103c10583c701861904176802f0b260af418f852f032100ce24e8abf08060f2c165403180420efc24e8177157e11cc29c83cb07460bac4aa82cd0bb900be2bb82bc80030934010803d081e00040938b13046e00c40d785cd005e141c29a402f8042149c0174031962605d4292402f824e000411b8175162600840ce817b007a0d24033840f078e2a9c066843b0a4a06bc55f84c90866071c0c7851f097a109c15d803305a200c4017811d04be1504028807b0ac2081408180fd06ca0124049808d011e0d7c288850f0b2e0d341118161140100ce0938001046e05d45898021033a05ec01e834900ce103c1e38aa7019a10ec29281af157e132425a81c7031e147c25e8427057604b4533807b06ca017c019826f039900ce019826f01ca0164344880d0e1e218c0da80f91319017e213809100bd049e0ce8001004200f409581e9005a103c12c817d073a049a095c03d00420334000803d033a00840e0812b00d611ec0af411d83b20c1408e415f857a2a3426e412b80d6070455f84d105f20af2092c8fb12422354495812511e5049e24f815e824b04940fe4093824e04ac4724091812200ce29e80330a9e08140f5809304460d141c941eb8902249a048c0e506d607ac18b89a5012226c20f5c9a9012226da0e6c2df10d107062698574800306740008021007a0704293840f03d6073417441eb8a4e103c12c847f0a060d5c17b41c1804200f4066821f004211dc01e840f078e06740e081ea838f070c0e38077010a022412d421f8a3e11dc01e843b01d200320f5c2bd05a2061c174408d8ac22544494821f11e20db404684ca838307ac540403d807a093208ec5fd11dd00f601081c108060c641a08175154e2c4c53081310b7e056403883f106fa0b342d18021068207045538b1306fa100c1e5831914c216fc0d081750262056403883f10032035c0ba83f1059a00f4167818f0a0a141c08e437d80420d040e08aa708060c6453085bf0ab90d060e080210632067412c832188f607c620185c483db07b422a84d683db0d0419241c18042) (ReplayFast.packedGroup 6 0x100446580e1004e0e340e9401d849a05d40098411001e00040748477004e01540118035016602f400e80390086024c523861102c2087403382bd0a42068c50b8a1305fe0742033c35505a5008e038807d0046048202ac0750046019a01ac33301b60404058403388ee100c1e589e4805711dc465812a80530fd41ad402790760f8c02888570f76216441d880b108a13bc22280d305e2090c2b84013801e00a42bc824f0166009c5a9802b0096077409684a504c2004a015c0270052093c00780b316a600040158033006a099c332403584ce074c3f887c30fee131c3fe402b8af22d4c24c81dd007900a62bc80270052003c126824f018202cc262816905ce098407c8401140e049402a8351020500a601a8027005229e423a801b0af203741264029806a00ac0078028806b009c2098abb0056003c057402b96a6009e015803508361404013824d02ea15e41278181052206fc0bd800f015e0d0c256828d01ae0adc0854035805614040138579049a00040ba824f0302158c1f883c1081e0ef40ad8035019e0bd40ea80a101f900ae0078027049a00ac2bc8175049e060455d80ae8057009c126856302ea15e4127818107e20a440078001157611dc067809b157e122c015409190361a6c19a889c80db22bc45888ad16b2015609c88ae808b1fc445788170bea1caa014c2e707ae0fec1d18128804f009c01480550002003c2bc80b302fe01b402280ed0085009e01480550ce600040ad800f008a03c4066811d02a201741298027098a25c413387fb036a1e9a014c00f01aa01540008029016615e4070817f008a010c048812305c228fc1dc85690a56043a014c001001e035407080550ce60114091840104c20b9c16e862f0051035612780b30002045c0078055081e17840bf80450086035404882db049a05a4081858f0a52043e0668141021d045e2bc8055094a2afa057c477022d02b624880af05e20afa02ac24f028e15e4056806d0166003c00080ab02fe014427980e100aa02442d78a3f05c2282a0a3c24f0af209340b48175028e126455f80dc828f000400780b300a205fc074815f0aa60242070c88d01c20f6c43e40dd81ba0ca205fc001001e02fc16a83c6826f188c0c04049828e229402488a8805319c433c868b0d1e1a7434c802904860ec4223412d90fa219c44688af115a226c197896f089215942af85950ae6121c5918b6e824701443e7887910fe21f44078123089e090c2a484ea82471f3c44087190bea203a05fc15f017e297204dc0e908060f2c091809b13b5048e1d18403079628e451a4117880203a4173826101f2289a07ac291067e04b414681f9090a06b2078c2670dd503b6048815b019a0474110404581861c2c34387bb104a20ec4058845050e2172019c04510bd00ae076802b00662a1206ac69910ae1fc444d82a9102d03361338670817f02a404ec15f08b6025642c82670fed023627d84f71039021642f885702fa216203bc15b09de223423386270fe100e634f881f0072217a035c4b1020a04dc285404590ae095442c8825098e20ca021c70b0df21bac32e82a90e4900e63fe82a91141003e2bc800e800708940dc8003017e00e431e83390089000e20c80030c3d00d619d84b7091d00ae2268087087d003e0158001001e12b424c824d01ae010c127803500be295421b808c80870004007802b095a126412680d702ea01dc18c804300d60b3c19d8329032a02745298085019a169c543407780560004007824d095a126406b817501aa05d424c80010086025400c806b06760ca406c8117032a02740d38077010a07740ab81d481bb12b424c80d7032a294c03b8359150d010e24c84ad0086136c274832881ab0e6c1cb8329013b06545298085084a2a1a04ac4ad0932035c04a804300d60ca419d8195010a169c529850a812b0e6c1fd4043867a01aa020c015008100ae000802b16a6130c000809d005609345a9824f016605a407a816b05fa13d42d9804309fa02542c48ac308a209bc3df82e101b9025628c857b090500ae1fc809d049a05d4000800f012a158c127829101ea0354207801d0a0603a423b848909160a2c076802b119611944ff821714e103b620783bf02c20b4a06ac09d049a000412780b302d203d406a816b00860bf204ec095000203b45a984c3013a05ac0c840ed800203b413e826f07ca1eb2076c00101da05ac0bf8a7081db00040bb40958002003c01a80ed01e2010404a829b02d6048c538404180021064027804082d7065c0b582690fde11843f5416b832e11a422e82690fe9048e27d812307da09a440087ff02d6201a0cbc54b08d2118442840ed96a603b2078c001001e00d40bb817f09da0bf428985b304fa03c41fc8aae8247204c26040f184de1ed2076c001001e00d4276819708ca048c13e84b301da03c419a419782fe0ed40c8ca7102ef13e427d827d1005048e13e83f71009045e24c84ad00e6135c274801b067903d6000800f002a00d204ec00f064e0e0c28e8015024609c40d4409582ee095c1c1851d012a048a01ac001006a12b424c808115760adc126824f01ae00f417283bd013a02840ad81d4807b020415b8563056a12b424c824d01ae093c55d839f0836045c04e83fd011900d600080f516a6093c05983d7032e0bf40c8803d053a00d20c8c19107b211a411c826f094d))) (q (q (ReplayFast.packedGroup 6 0x100c1e583a3005628d201bc79908b61e5201ac6810ea20a8c33c402d805a1b5414b8750805b0a8414a86f8805728e41c388a8804b029c04583990475004e000846d0025005e032849b15ca106401580ca8027002400b80130afa08b40334013801200b40128417002e019c116803d0bc2140c164840b093a04f403783f704f2004c2b7857f0b120622016c01700ce002411685fb0022059402984a3065a2a3c54e82c90056084a00bc017005a00240338aab0692013c09a8153169a001a016c03d07ee005c0048025082e00d455d827900260b6c0164035881600f401a813d07ee00f400b82790076004a01ac00900ce0e4400b8025151e00f45a682c50592046c153821b01ee00d41fb84f4806b16cc2dc85430a2a15b413c874b00860a0c39b402584f209bc1ee40178012005c0128066805b13d42d985890aae114426682651655005e036801702960024037855705aa16c200bc0170012189403784f70012012c1a58a7104de124a015c14f0292128c032822d15ca00440db808b066e067c07382730c7a27a200bc0090c4a078c00b842108462bac030807b1555009631281e3002e1084211802515d62a0c030807a802f2b3c0a9894d022a0e540164007809e001c082401586ba0572004c46d0012009c1084009800209bc00a8a3d0072002400b8415065a2d3404f814b06f629942ad89631681005e01c801500120cb41578b4d01460a3c1bd855b14ca082412380370056010401a84f50b6603fc00b81c3045a079c01f818705aa2ac2020c209046625a2015c49b0056151a01cc01506c20fdc01c401580120104033832d169a08b4113837b002a156c4b48a64808301b401cc049007229c201fc04104ca09b201cc03f007100260138008808b2b2c1a7897d154212bc0aa8218802709bc39b400988da0844009827900120a640338051045a0cb41378732801300240b483f90cb500ce11b8a9d0a0a01c2009c27904de197a004c0090066002400181e08013002400980668013002402c40398e660a6432f40098072000c004804d00aa01441168047008901561fb853e809b10c402a822d039600e40048069065a000c15d84ed0a7e159c27a804d04ca00fa026c5bb0b0616e428a85b30aa2000c0c7805f00b60d9c026856d0ade080c0a1813f028a175429b4069808e015601c800300a1011615781bb058e0dec2c68a6109762b6201ec27916b500e61fc803900aa00e411683cd02220bca01cc46d04f2000c004803d00d213b427a8a710b7616d427c85830072198c0a1856f008901a63c3878507c213e43bc403d8012000c27a85b307120b6c01e86cc80b3000c204405588ee08b40d881ab0c8a29040f9404785e60f34004805880770eb42b74009800200ec00483c9081500ee0008067000601b403480030012102454e840b0076015413c84ed099a13d42ab85b30b72061428a82af00b609bc0238742807700ec204406987f201a2036c26f04f20f9439d406980060024204805104de09e42028737155a0b6c1c4405184de09e41f3403b84de09e432f84050e6e1d0c2708738804b08d411382b90115002601d823305e62a84322802502aa094c03480670012107a01dc01300a2019c11b832d0a7600ec553405180260144033c27f07d50146001823700da0cb429d82c300ce140424c84cf0582141c21e80510802166406282f905f60e02038cacb09420d3c33b839902ba142c21a8a9e80db13741d0839900f602ec28540678cee16f426d406395d607bc0ee405f8b6616e431a805b8cc210bc3a54059954225f453080970265015624e8abe80a3075c59d8380800f001c575404f82a6104c086404989f213ec3cf40458cce1dfa021c6cd052e1d2a020c2770e7100fe15182950cd500f62768661085e0d8c3a584cd055e020201dc14d018d00e613c876480270004009403786ea0dcc285403586f21232019c27d0a6500ae25c84b70115009e000801d8006066c009c27f00060fca007c4990d61002e01f856e800715e4009800300160c6439180270006002c0098319096a00f2005c57900060074007800b002600040f1815e803b15e400e800b0006009e09b824e803b000400780c30016000c009801d0056185c059805f00ee009c042824d02d2299c07b85af0b8e14a42ac804902120162013c15b09ee22443fd83e9007500760058003003a05d40c0824e803b000c23b8251002610542b180010522060452081bd01ea007415b81670a0e110200ec28d157a021c01b82d68017002c31280128017003c0008013002a0074127800b01d20be4019401d8296004a001c579001e000c009801d0e46009c000824f006a00e40598127011a05c451f862b0cca0e3c121805a8073215c022854500d9000e00e8013002a01040008419009e05e403180650bf6000c07d40278026138c00ec57900720074007800100a20f5c0af817f004e074c51f8b26803b007418c80128073007425a8012803b15e400e40359016099c3d3402b83ae03a4019402392e6171a00ec00f000205fc00e80a902be027401183ff07ae00aa011c01d000205fc011816900261054000800f02be13bc054809d00a2023c05f84450166216415f80908067056c23b8403079600cc0568a308047007412980ab0002003c0ad80a9013a11dc20183cb0b490076007800102fe0074074847704c2) (ReplayFast.packedGroup 5 0x1cc11481c5080626e2005c01304de0114010801304c609bc00187990c020074002879100920094014822d06fe2a7409e82b30562062c1d4801100120e2c00b841705561334254846f0016167c1e985890661005e0178b63163a182a008c22d000603442fd8011002e05cc0e440298006004c131826f003a00943a884fb03261e440108653005a00ac01482c90436073c55a84cd0716189400440298052006a015c003002609bc1318021000a1ddc09780d307be100c4ed402580262d34157837b01b6156c52080428043004c002826304de09ac3c480030d79004e013801d001a004c0188653000e08dc19687a700e61fec3f88749008a0a8422f80468027009c00e800d0fe21d240c98007000a1ff4022802b08b6111400e800500261bac1168a9d06fe103419682b305621f3c3d3818b01720ea41b4824a802700f4150802309f21f8a006c013081100265998766800f019c25f8067007d00160038021004a000c00280090775001601280030042001c00d8749016a003406486650fb2011420082f1000a261a006c0070036009400180210e9202d43ec8045081e00e4178800d1312117c3f8400d808a00843ec82f107c6001c2078025000600e400e80ab006e0efc01d8163057a1ff421d8463001900ee012801d069207fa01bc9d101ca038c49f8a7b13c10096010802700ce09d43564021803a098c137826b00420004352402184c609bc001877701a60114003801b003a0f8c1788025081e00e401b802101d600ec2e18b5513a6101c4a1403b800600c411b81630ca60bbc53b84070ece01744b24037800e000c022877705e20094207803901562c544e94021808a000c3bb82f1004226240b18036804b100426c80c90032261a00dc01b04c609bc13586690006193200dc67104f209fc32f80030c9500160eb803b06e20bd417c81e50112021c00d80db031a170400280e501be0c5446d40218076101c4bc4007803a001c2098aab0afa054c567820d0042253409d808b0132047c1568509169a01aa010caab0afa2b3c00380a702b9001e00e8aab00f2022403f80870096059c01283b3009e0dd4003828907320dbc20980210a050096043801d0afa012c044807f004a018c089801c80970074210894c803b00740f04049849200da023c24102de2b440da80ef0b0e086c28d82810585011604a80010f2a098c3fb402f8ee2098c3e74005800a00bc474845311f100be191831d1391006601d81d705f20dc400c80d9005d00de01b8790808709742864041808a0d241c2403f8d5a098c352403d82de05b43a480030d5900ee17a82f900f2162a01cc2f9018a0c6a015c47701d2)) (q (ReplayFast.packedGroup 4 0x5a4079824b0f4d00360038279000a00740098477046e041c05a800b12fa2a8425081310b1a29840fa815903be05cc05281f714fa035a005c7f1003a004c22c80038006092c19687a6800f001c000400995ae0002001c0030dd5001e006801c800700f43f84001803a000c0004005803a00060008006800700740058a9d05620dfc098822d065a000c0c98791000a11643008045088a005424e8017001e00445478009005e2d8c0418776801f000c3a884fb045a298401a815903be0294185800f02d2008c3cc4017802a00740058a9d05620dfc0988005000618040208476802b002c002801d153a0ac41bf8131045a0cb423b84a1006607d40b981c903ee025c08c81588017001400e800b002e0cb2005c0030032001400a800b099a1e4422c8749003a115c00f8153003602dc017840f0eee04bc069804508ee00e417882371366060c161401f800a007c00e40198006005400e80050f1211dc11b832d08ae0fd40228749154e2c4c3bb812f0806060c06982f1003226ca00ac005003a005400fc2c9003a005e11b8476802b000c00e8601002e1e6411b800f014a00541614017800a12f423b400b87c61dda002c00b0042001400e80030e9200c411b8653065a01cc1ea8163154e1ddc09780d307be005c24f82c3003e060c52b8056802f) (ReplayFast.packedGroup 2 0x270006098c13780008007000c00382790089000e002801d000e09e400987f1088a11dc004854d003602d4002801d046e1fc400984590066000a004c01308ee001c13c87f1088a116400483f5001a006c00580eb01720cac3e783190f85002e002801308ee007411b87f1088a116400584a103ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15656 : (runProg 6 (evenMask 217) (s15656,get4 s15656 0) p15656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h100 h109 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s15656 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5511,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),Z7635,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R Z4308 u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z5784 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1469,Z2735,(R Z4986 u115 115)⟩,⟨⟨(R Z649 u109 109),Z6788,(R Z649 u109 109),(R Z649 u109 109)⟩,(R u36 Z1820 36),(R u126 Z3207 126),Z5240⟩,⟨⟨(R Z915 u114 114),Z7147,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2024,Z3760,(R (R Z5395 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5600 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,Z7806,Z1205,Z1205⟩,(R u127 Z2435 127),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5835 u109 109) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u62 Z1518 62),(R u126 Z2813 126),(R Z5073 u91 91)⟩,⟨⟨(R Z703 u94 94),Z6825,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u36 Z1836 36),Z3390,(R Z5285 u109 109)⟩,⟨⟨Z1000,Z7207,Z1000,Z1000⟩,Z2076,Z3829,(R Z5424 u91 91)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5628 u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u57 Z1242 57),(R Z2504 u128 128),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z485,Z6173,Z485,Z485⟩,(R (R Z1653 u92 92) u94 94),(R (R Z2899 u54 54) u64 64),(R Z5180 u114 114)⟩,⟨⟨(R u12 Z770 12),Z6866,(R u12 Z770 12),(R u12 Z770 12)⟩,(R Z1922 u109 109),Z3589,(R (R Z5321 u91 91) u114 114)⟩,⟨⟨Z1070,Z7261,Z1070,Z1070⟩,Z2180,Z3873,(R Z5460 u91 91)⟩⟩,⟨⟨⟨Z288,(R Z5715 u124 124),Z288,Z288⟩,(R u28 Z1395 28),Z2671,Z4941⟩,⟨⟨(R u12 Z551 12),Z6744,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1729,(R u57 Z2942 57),(R (R Z5214 u91 91) u109 109)⟩,⟨⟨(R u1 Z823 1),Z6906,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1975,Z3708,Z5349⟩,⟨⟨(R Z1101 u54 54),Z7470,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u36 Z2250 36),(R Z4116 u124 124),(R (R Z5485 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5518,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1158 71),Z7665,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2316 u46 46),(R Z4328 u91 91)⟩,⟨⟨(R u71 Z332 71),(R Z5798 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1487,Z2749,(R Z5010 u124 124)⟩,⟨⟨(R Z675 u46 46),Z6806,(R Z675 u46 46),(R Z675 u46 46)⟩,(R u36 Z1824 36),(R u127 Z3257 127),Z5244⟩,⟨⟨(R Z966 u115 115),Z7156,(R Z966 u115 115),(R Z966 u115 115)⟩,(R u36 Z2042 36),Z3776,(R Z5401 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5609 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1215,Z7817,Z1215,Z1215⟩,(R (R Z2475 u46 46) u64 64),(R Z4462 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5850 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1554,Z2826,(R Z5092 u91 91)⟩,⟨⟨(R u7 Z722 7),Z6834,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1843 36),Z3456,(R Z5296 u124 124)⟩,⟨⟨(R Z1017 u92 92),Z7222,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2080,Z3833,(R Z5432 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5633 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u28 Z1291 28),(R u57 Z2518 57),(R Z4724 u124 124)⟩,⟨⟨(R Z489 u76 76),Z6469,(R Z489 u76 76),(R Z489 u76 76)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2905,(R Z5193 u91 91)⟩,⟨⟨Z787,Z6872,Z787,Z787⟩,Z1928,Z3596,(R (R Z5325 u91 91) u124 124)⟩,⟨⟨Z1075,Z7267,Z1075,Z1075⟩,Z2200,Z3877,(R (R Z5467 u91 91) u114 114)⟩⟩,⟨⟨⟨Z295,(R Z5748 u124 124),Z295,Z295⟩,(R u28 Z1401 28),Z2677,(R Z4950 u124 124)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z6751,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,(R Z1760 u100 100),(R u57 Z2947 57),(R Z5219 u91 91)⟩,⟨⟨Z864,Z6912,Z864,Z864⟩,(R u7 Z1992 7),Z3715,Z5375⟩,⟨⟨Z1109,Z7541,Z1109,Z1109⟩,Z2254,(R Z4166 u114 114),(R (R Z5492 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5564 u109 109) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1167 71),Z7707,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 Z2388 126),(R Z4342 u91 91)⟩,⟨⟨(R u7 Z340 7),(R (R Z5812 u107 107) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2767 u113 113) u125 125),(R Z5036 u114 114)⟩,⟨⟨Z679,Z6811,Z679,Z679⟩,(R u36 Z1828 36),Z3328,(R Z5268 u107 107)⟩,⟨⟨(R u28 Z975 28),Z7195,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2050,Z3783,(R (R Z5406 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5613,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1221,Z7828,Z1221,Z1221⟩,Z2485,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5860 u114 114) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u127 Z1588 127),Z2855,Z5138⟩,⟨⟨(R u71 Z739 71),Z6856,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1885,Z3528,(R Z5310 u124 124)⟩,⟨⟨(R Z1022 u92 92),Z7230,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u57 Z2089 57),Z3858,(R Z5436 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5638 u114 114) u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2586 u54 54),Z4923⟩,⟨⟨(R u12 Z500 12),Z6725,(R u12 Z500 12),(R u12 Z500 12)⟩,(R u65 Z1698 65),Z2917,(R Z5200 u109 109)⟩,⟨⟨Z799,Z6877,Z799,Z799⟩,(R (R Z1949 u46 46) u54 54),Z3620,(R Z5338 u124 124)⟩,⟨⟨Z1079,Z7274,Z1079,Z1079⟩,(R Z2213 u59 59),(R Z3914 u91 91),(R (R Z5474 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5756 u107 107) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u28 (R u12 Z1406 12) 28),(R u36 Z2683 36),(R (R Z4964 u91 91) u124 124)⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z6759,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,(R u36 Z1773 36),(R u62 (R u57 Z2971 57) 62),Z5225⟩,⟨⟨Z883,Z6934,Z883,Z883⟩,(R u71 Z2010 71),Z3722,(R Z5380 u124 124)⟩,⟨⟨Z1121,Z7603,Z1121,Z1121⟩,(R u12 Z2258 12),(R Z4196 u91 91),(R (R (R Z5497 u91 91) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5578 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),Z7725,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2394 126),(R Z4354 u91 91)⟩,⟨⟨(R u71 Z363 71),(R (R Z5824 u109 109) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1510 62),(R u126 Z2800 126),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨Z693,Z6816,Z693,Z693⟩,(R u36 Z1832 36),Z3341,(R Z5275 u124 124)⟩,⟨⟨(R u28 Z987 28),Z7200,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2064,Z3805,(R Z5415 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5619 u107 107) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1228,Z2495,(R Z4668 u124 124)⟩,⟨⟨(R u12 Z456 12),Z5963,(R u12 Z456 12),(R u12 Z456 12)⟩,(R Z1600 u91 91),(R u127 Z2866 127),(R (R Z5159 u107 107) u114 114)⟩,⟨⟨(R u71 Z748 71),Z6860,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1903,Z3550,(R Z5317 u91 91)⟩,⟨⟨Z1056,Z7234,Z1056,Z1056⟩,(R Z2161 u46 46),Z3862,(R Z5440 u91 91)⟩⟩,⟨⟨⟨Z261,(R (R Z5645 u115 115) u124 124),Z261,Z261⟩,(R u28 Z1344 28),Z2666,(R Z4931 u114 114)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z6733,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,(R u36 Z1723 36),(R Z2926 u128 128),(R Z5209 u91 91)⟩,⟨⟨(R Z806 u76 76),Z6883,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1966,Z3672,(R Z5344 u109 109)⟩,⟨⟨Z1087,Z7285,Z1087,Z1087⟩,Z2245,(R Z4062 u91 91),(R (R (R Z5479 u91 91) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5766 u109 109) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 (R u12 Z1410 12) 28),(R (R (R Z2715 u100 100) u114 114) u115 115),(R Z4977 u124 124)⟩,⟨⟨Z609,Z6763,Z609,Z609⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),(R u62 (R u57 Z3130 57) 62),(R Z5233 u124 124)⟩,⟨⟨Z901,Z7046,Z901,Z901⟩,(R u71 Z2018 71),Z3738,(R Z5390 u109 109)⟩,⟨⟨(R Z1127 u94 94),Z7613,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u36 (R u12 Z2262 12) 36),(R Z4256 u91 91),(R Z5503 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5513 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),Z7660,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R Z4316 u91 91)⟩,⟨⟨(R u71 Z329 71),(R Z5786 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1470,(R Z2740 u54 54),Z4987⟩,⟨⟨(R Z650 u109 109),Z6789,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u36 Z1821 36),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5241 u114 114)⟩,⟨⟨(R Z916 u114 114),Z7148,(R Z916 u114 114),(R Z916 u114 114)⟩,Z2030,Z3762,(R Z5397 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5601,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1207,Z7808,Z1207,Z1207⟩,(R u127 Z2437 127),(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z5841 u114 114) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u62 Z1519 62),(R u126 Z2818 126),Z5078⟩,⟨⟨(R Z704 u94 94),Z6827,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u36 Z1837 36),Z3437,(R (R Z5286 u109 109) u114 114)⟩,⟨⟨Z1008,Z7208,Z1008,Z1008⟩,(R Z2077 u100 100),Z3830,(R (R Z5425 u91 91) u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5629 u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1248 57),(R Z2506 u128 128),(R Z4714 u124 124)⟩,⟨⟨Z486,Z6175,Z486,Z486⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z2900 u54 54) u64 64),(R (R Z5181 u114 114) u124 124)⟩,⟨⟨(R u12 Z771 12),Z6867,(R u12 Z771 12),(R u12 Z771 12)⟩,(R Z1923 u109 109),Z3591,(R (R Z5322 u91 91) u115 115)⟩,⟨⟨Z1072,Z7263,Z1072,Z1072⟩,(R (R Z2183 u105 105) u122 122),Z3874,(R (R Z5462 u91 91) u124 124)⟩⟩,⟨⟨⟨Z289,(R (R Z5730 u109 109) u124 124),Z289,Z289⟩,(R u28 (R u12 Z1397 12) 28),(R u36 Z2672 36),(R Z4944 u109 109)⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z6746,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,Z1743,(R u57 Z2943 57),(R Z5215 u91 91)⟩,⟨⟨(R u65 Z840 65),Z6909,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1976,Z3710,(R Z5350 u124 124)⟩,⟨⟨(R Z1102 u54 54),Z7472,(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u36 (R u12 Z2251 12) 36),(R Z4130 u91 91),(R (R (R Z5486 u91 91) u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5519 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),Z7666,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2318 u46 46),(R Z4332 u91 91)⟩,⟨⟨(R u71 Z333 71),(R (R Z5800 u107 107) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2755,(R Z5019 u124 124)⟩,⟨⟨(R Z676 u46 46),Z6807,(R Z676 u46 46),(R Z676 u46 46)⟩,(R u36 Z1825 36),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5245 u124 124)⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z7173,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,Z2044,Z3778,(R (R Z5403 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5610,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1217,Z7821,Z1217,Z1217⟩,(R (R Z2477 u46 46) u64 64),(R Z4548 u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z5854 u114 114) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1581,Z2829,(R Z5099 u91 91)⟩,⟨⟨(R u7 Z723 7),Z6835,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1844 36),Z3458,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R Z1018 u92 92),Z7223,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z2081 u100 100),Z3837,(R Z5433 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5634,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1313,(R Z2581 u54 54),(R Z4906 u91 91)⟩,⟨⟨(R Z490 u76 76),Z6695,(R Z490 u76 76),(R Z490 u76 76)⟩,(R u1 Z1672 1),Z2910,Z5195⟩,⟨⟨Z788,Z6874,Z788,Z788⟩,Z1931,Z3613,Z5329⟩,⟨⟨Z1076,Z7268,Z1076,Z1076⟩,Z2207,Z3878,(R (R Z5468 u91 91) u115 115)⟩⟩,⟨⟨⟨Z296,(R Z5750 u124 124),Z296,Z296⟩,(R u28 (R u12 Z1402 12) 28),(R u36 Z2678 36),(R Z4952 u91 91)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z6755,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,(R (R Z1761 u100 100) u114 114),(R (R u57 Z2948 57) u59 59),(R (R Z5220 u91 91) u124 124)⟩,⟨⟨Z871,Z6919,Z871,Z871⟩,(R u7 Z1993 7),Z3716,(R Z5376 u114 114)⟩,⟨⟨Z1114,Z7570,Z1114,Z1114⟩,(R u12 Z2255 12),(R Z4182 u124 124),(R (R (R Z5494 u91 91) u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5572 u114 114) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1169 71),Z7710,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 Z2390 126),(R Z4344 u91 91)⟩,⟨⟨(R u7 Z344 7),(R (R Z5814 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u62 Z1504 62),(R Z2769 u125 125),(R Z5037 u115 115)⟩,⟨⟨Z680,Z6812,Z680,Z680⟩,(R u36 Z1829 36),Z3331,Z5270⟩,⟨⟨Z976,Z7197,Z976,Z976⟩,Z2054,Z3789,(R Z5409 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5615 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,Z7830,Z1223,Z1223⟩,Z2487,(R (R Z4642 u109 109) u124 124)⟩,⟨⟨Z440,(R (R Z5864 u115 115) u124 124),Z440,Z440⟩,(R u127 Z1589 127),(R u127 Z2859 127),(R Z5142 u114 114)⟩,⟨⟨(R u71 Z742 71),Z6857,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1888,Z3531,(R Z5313 u91 91)⟩,⟨⟨Z1023,Z7231,Z1023,Z1023⟩,(R u57 Z2095 57),Z3859,(R (R Z5437 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5639 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2620,Z4924⟩,⟨⟨(R u12 Z503 12),Z6726,(R u12 Z503 12),(R u12 Z503 12)⟩,(R (R Z1706 u105 105) u113 113),Z2920,Z5205⟩,⟨⟨Z800,Z6878,Z800,Z800⟩,Z1951,Z3649,Z5341⟩,⟨⟨Z1081,Z7276,Z1081,Z1081⟩,Z2242,(R Z3915 u91 91),(R (R (R Z5475 u91 91) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5759 u107 107) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1407 28),(R u36 Z2685 36),Z4966⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z6760,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,Z1791,(R u62 (R u57 Z2972 57) 62),Z5228⟩,⟨⟨Z891,Z7011,Z891,Z891⟩,(R u71 Z2012 71),Z3733,(R Z5383 u107 107)⟩,⟨⟨(R Z1123 u94 94),Z7605,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u36 Z2259 36),(R Z4246 u124 124),(R (R Z5499 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5579 u115 115) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z7798,Z1182,Z1182⟩,(R Z2396 u109 109),(R Z4356 u91 91)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u62 Z1513 62),(R u126 Z2806 126),(R (R Z5049 u115 115) u124 124)⟩,⟨⟨(R Z699 u94 94),Z6817,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u36 Z1833 36),Z3382,(R (R Z5277 u107 107) u109 109)⟩,⟨⟨(R u28 Z988 28),Z7202,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2070,Z3806,(R Z5420 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5623 u107 107) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1231,Z2498,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨Z472,Z5971,Z472,Z472⟩,Z1606,(R Z2874 u115 115),(R (R Z5163 u107 107) u124 124)⟩,⟨⟨(R u71 Z751 71),Z6861,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1909,Z3551,(R (R Z5318 u91 91) u107 107)⟩,⟨⟨Z1058,Z7242,Z1058,Z1058⟩,(R Z2162 u46 46),Z3863,(R (R Z5441 u91 91) u124 124)⟩⟩,⟨⟨⟨Z264,Z5647,Z264,Z264⟩,(R u28 Z1346 28),Z2667,Z4934⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z6740,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,(R u36 Z1724 36),(R Z2928 u128 128),(R Z5211 u91 91)⟩,⟨⟨(R Z807 u76 76),Z6901,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1972,Z3677,Z5345⟩,⟨⟨Z1088,Z7288,Z1088,Z1088⟩,(R u12 Z2246 12),(R Z4064 u91 91),(R (R Z5481 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5772 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u28 (R u12 Z1411 12) 28),(R (R (R (R Z2716 u100 100) u114 114) u115 115) u124 124),Z4980⟩,⟨⟨Z628,Z6775,Z628,Z628⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),(R u62 (R u57 Z3131 57) 62),Z5236⟩,⟨⟨Z904,Z7048,Z904,Z904⟩,(R u71 Z2019 71),Z3739,(R (R Z5391 u109 109) u114 114)⟩,⟨⟨(R Z1128 u94 94),Z7614,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z4261,(R (R Z5504 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5514,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z7662,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z4318 u91 91)⟩,⟨⟨(R u71 Z330 71),(R (R Z5789 u107 107) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1471,(R Z2741 u54 54),Z4988⟩,⟨⟨(R Z651 u109 109),Z6790,(R Z651 u109 109),(R Z651 u109 109)⟩,(R u36 Z1822 36),(R u127 (R u123 Z3255 123) 127),(R Z5242 u115 115)⟩,⟨⟨Z938,Z7153,Z938,Z938⟩,(R u36 Z2036 36),Z3763,(R Z5398 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5606 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1209,Z7810,Z1209,Z1209⟩,(R (R Z2449 u107 107) u109 109),(R Z4416 u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R Z5845 u115 115) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u62 Z1520 62),(R Z2821 u114 114),(R Z5086 u124 124)⟩,⟨⟨(R u7 Z716 7),Z6828,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z1838 36),Z3451,(R (R Z5290 u109 109) u124 124)⟩,⟨⟨Z1009,Z7219,Z1009,Z1009⟩,(R Z2078 u100 100),Z3831,(R Z5427 u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5630 u109 109) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1253 57),(R u57 Z2509 57),(R Z4716 u124 124)⟩,⟨⟨(R Z487 u76 76),Z6245,(R Z487 u76 76),(R Z487 u76 76)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2902 u54 54) u64 64),(R (R Z5185 u115 115) u124 124)⟩,⟨⟨(R u12 Z776 12),Z6869,(R u12 Z776 12),(R u12 Z776 12)⟩,Z1924,Z3594,(R Z5323 u91 91)⟩,⟨⟨Z1073,Z7265,Z1073,Z1073⟩,(R (R Z2185 u105 105) u122 122),Z3875,(R (R Z5464 u91 91) u107 107)⟩⟩,⟨⟨⟨Z293,(R Z5736 u124 124),Z293,Z293⟩,(R u28 Z1398 28),(R u36 Z2674 36),Z4945⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z6748,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,Z1756,(R u57 Z2945 57),(R (R Z5216 u91 91) u114 114)⟩,⟨⟨(R u65 Z843 65),Z6910,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1977,Z3712,(R Z5365 u109 109)⟩,⟨⟨Z1103,Z7484,Z1103,Z1103⟩,(R u12 Z2252 12),Z4150,(R (R Z5488 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5540 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),Z7668,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2320 u46 46),(R (R Z4334 u91 91) u107 107)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2761,(R (R Z5027 u107 107) u124 124)⟩,⟨⟨(R Z677 u46 46),Z6809,(R Z677 u46 46),(R Z677 u46 46)⟩,(R u36 Z1826 36),Z3319,Z5261⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z7176,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,(R u36 Z2047 36),Z3780,(R Z5404 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5611 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1219,Z7823,Z1219,Z1219⟩,(R (R Z2480 u46 46) u64 64),(R Z4582 u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1582,(R u127 Z2853 127),(R (R Z5100 u91 91) u124 124)⟩,⟨⟨(R u71 Z733 71),Z6837,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1871,Z3498,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨Z1019,Z7225,Z1019,Z1019⟩,(R Z2082 u100 100),Z3840,(R (R Z5434 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5635,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z2582 u54 54),(R Z4919 u124 124)⟩,⟨⟨(R Z492 u76 76),Z6723,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u65 Z1689 65),Z2914,Z5197⟩,⟨⟨Z794,Z6875,Z794,Z794⟩,Z1937,Z3615,Z5333⟩,⟨⟨Z1077,Z7270,Z1077,Z1077⟩,(R Z2210 u59 59),Z3879,(R Z5469 u91 91)⟩⟩,⟨⟨⟨Z298,(R Z5754 u107 107),Z298,Z298⟩,(R u28 Z1403 28),(R u36 Z2680 36),(R Z4953 u91 91)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z6756,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,(R (R Z1762 u100 100) u114 114),(R u62 (R u57 Z2966 57) 62),Z5222⟩,⟨⟨Z877,Z6920,Z877,Z877⟩,(R u7 Z1997 7),Z3719,(R Z5377 u115 115)⟩,⟨⟨Z1115,Z7586,Z1115,Z1115⟩,(R u36 Z2256 36),(R Z4184 u124 124),(R (R Z5495 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5574 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1171 71),Z7713,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 Z2391 126),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u71 Z361 71),(R Z5819 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 Z1507 62),(R (R Z2770 u113 113) u125 125),Z5038⟩,⟨⟨Z689,Z6813,Z689,Z689⟩,(R u36 Z1830 36),Z3335,(R Z5271 u114 114)⟩,⟨⟨(R u28 Z978 28),Z7198,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2058,Z3801,(R (R Z5410 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5617 u107 107) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1225,Z7844,Z1225,Z1225⟩,Z2489,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u12 Z452 12),(R (R Z5866 u115 115) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,(R u127 Z1594 127),(R u127 Z2860 127),Z5144⟩,⟨⟨(R u71 Z745 71),Z6858,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1898,Z3534,(R Z5314 u91 91)⟩,⟨⟨Z1032,Z7232,Z1032,Z1032⟩,(R Z2157 u46 46),Z3860,(R (R Z5438 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5640 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u28 Z1342 28),Z2632,Z4926⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z6727,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1712,Z2923,(R Z5206 u124 124)⟩,⟨⟨Z804,Z6879,Z804,Z804⟩,Z1953,Z3656,Z5342⟩,⟨⟨Z1082,Z7278,Z1082,Z1082⟩,Z2243,Z4057,(R (R (R Z5476 u91 91) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5762 u109 109) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 (R u12 Z1408 12) 28),(R u36 Z2686 36),Z4972⟩,⟨⟨(R u12 Z568 12),Z6761,(R u12 Z568 12),(R u12 Z568 12)⟩,(R (R Z1813 u100 100) u107 107),(R (R Z3092 u59 59) u64 64),(R Z5229 u114 114)⟩,⟨⟨Z892,Z7029,Z892,Z892⟩,(R u71 Z2013 71),Z3735,(R (R Z5384 u107 107) u114 114)⟩,⟨⟨(R Z1124 u94 94),Z7607,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u36 (R u12 Z2260 12) 36),(R Z4248 u124 124),(R (R Z5500 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5582 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1197,Z7799,Z1197,Z1197⟩,Z2401,(R Z4358 u91 91)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u62 Z1515 62),(R u126 Z2807 126),(R Z5052 u124 124)⟩,⟨⟨(R Z701 u94 94),Z6818,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u36 Z1834 36),Z3384,(R Z5278 u107 107)⟩,⟨⟨(R u28 Z990 28),Z7203,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2071,Z3808,(R Z5421 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5625 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1232,(R Z2501 u128 128),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z476,Z6041,Z476,Z476⟩,(R Z1630 u64 64),Z2878,(R Z5176 u124 124)⟩,⟨⟨Z758,Z6864,Z758,Z758⟩,(R Z1919 u109 109),Z3566,(R (R Z5319 u91 91) u109 109)⟩,⟨⟨Z1060,Z7247,Z1060,Z1060⟩,Z2175,Z3866,(R (R Z5456 u91 91) u109 109)⟩⟩,⟨⟨⟨Z267,(R Z5648 u124 124),Z267,Z267⟩,(R u28 Z1347 28),Z2668,(R Z4935 u124 124)⟩,⟨⟨(R u12 Z547 12),Z6741,(R u12 Z547 12),(R u12 Z547 12)⟩,(R u36 Z1726 36),(R Z2929 u128 128),(R Z5212 u91 91)⟩,⟨⟨(R Z809 u76 76),Z6903,(R Z809 u76 76),(R Z809 u76 76)⟩,Z1973,Z3696,(R Z5346 u114 114)⟩,⟨⟨Z1093,Z7337,Z1093,Z1093⟩,Z2248,Z4082,(R (R (R Z5482 u91 91) u109 109) u114 114)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5777 u114 114) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u28 (R u12 Z1413 12) 28),(R (R (R Z2717 u100 100) u115 115) u124 124),Z4981⟩,⟨⟨Z646,Z6785,Z646,Z646⟩,(R (R Z1817 u107 107) u115 115),(R u62 Z3183 62),Z5237⟩,⟨⟨(R Z912 u114 114),Z7049,(R Z912 u114 114),(R Z912 u114 114)⟩,(R u71 Z2021 71),Z3756,(R Z5393 u109 109)⟩,⟨⟨(R u7 Z1132 7),Z7623,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),Z4274,(R (R Z5506 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5515 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),Z7663,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2310,(R Z4326 u91 91)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5794 u107 107) u109 109) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1472,(R Z2744 u54 54),(R Z4989 u124 124)⟩,⟨⟨Z652,Z6791,Z652,Z652⟩,(R u36 Z1823 36),(R u127 (R u123 Z3256 123) 127),Z5243⟩,⟨⟨Z942,Z7154,Z942,Z942⟩,(R u36 Z2041 36),Z3775,Z5400⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5608 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1213,Z7813,Z1213,Z1213⟩,Z2454,Z4454⟩,⟨⟨(R u71 Z370 71),(R Z5848 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1553,Z2825,(R Z5089 u91 91)⟩,⟨⟨(R u7 Z720 7),Z6833,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1839 36),Z3454,Z5294⟩,⟨⟨Z1012,Z7220,Z1012,Z1012⟩,(R Z2079 u100 100),Z3832,(R (R Z5429 u91 91) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z5632 u114 114),Z194,Z194⟩,(R u57 Z1254 57),(R u57 Z2512 57),(R Z4722 u124 124)⟩,⟨⟨(R Z488 u76 76),Z6333,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1656 u94 94) u128 128),(R (R Z2904 u54 54) u64 64),(R Z5190 u124 124)⟩,⟨⟨(R u12 Z777 12),Z6870,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1925,Z3595,(R Z5324 u91 91)⟩,⟨⟨Z1074,Z7266,Z1074,Z1074⟩,(R (R Z2187 u105 105) u122 122),Z3876,(R Z5466 u91 91)⟩⟩,⟨⟨⟨Z294,(R (R Z5741 u114 114) u124 124),Z294,Z294⟩,(R u28 (R u12 Z1400 12) 28),(R u36 Z2676 36),Z4949⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z6749,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,(R (R Z1759 u100 100) u114 114),(R u57 Z2946 57),(R Z5218 u91 91)⟩,⟨⟨(R u65 Z849 65),Z6911,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1987 7),Z3713,(R Z5371 u124 124)⟩,⟨⟨Z1105,Z7493,Z1105,Z1105⟩,(R u36 Z2253 36),(R Z4158 u109 109),(R Z5490 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5549 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),Z7680,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2386 126),(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2766 u113 113) u125 125),(R (R Z5034 u109 109) u124 124)⟩,⟨⟨(R Z678 u46 46),Z6810,(R Z678 u46 46),(R Z678 u46 46)⟩,(R u36 Z1827 36),Z3326,(R Z5266 u124 124)⟩,⟨⟨Z970,Z7194,Z970,Z970⟩,(R u36 Z2049 36),Z3782,(R Z5405 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z5612 u115 115),Z88,Z88⟩,⟨Z1220,Z7825,Z1220,Z1220⟩,Z2484,(R Z4584 u124 124)⟩,⟨⟨(R u65 Z424 65),(R (R Z5858 u114 114) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u127 Z1583 127),Z2854,(R Z5125 u124 124)⟩,⟨⟨(R u71 Z736 71),Z6838,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1879,Z3505,(R Z5308 u124 124)⟩,⟨⟨(R Z1021 u92 92),Z7227,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u57 Z2086 57),Z3841,(R (R Z5435 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5636 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z2585 u54 54),(R Z4922 u91 91)⟩,⟨⟨(R u12 Z497 12),Z6724,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u65 Z1692 65),Z2916,Z5198⟩,⟨⟨Z798,Z6876,Z798,Z798⟩,(R (R Z1948 u46 46) u54 54),Z3619,Z5337⟩,⟨⟨Z1078,Z7273,Z1078,Z1078⟩,(R Z2212 u59 59),Z3881,(R (R Z5471 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5755 u107 107) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u28 (R u12 Z1404 12) 28),(R u36 Z2682 36),(R Z4962 u91 91)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z6757,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,(R (R Z1764 u100 100) u114 114),(R u62 (R u57 Z2970 57) 62),Z5224⟩,⟨⟨Z882,Z6927,Z882,Z882⟩,(R u71 Z2007 71),Z3721,Z5378⟩,⟨⟨Z1118,Z7598,Z1118,Z1118⟩,(R u36 (R u12 Z2257 12) 36),(R Z4194 u91 91),(R (R Z5496 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5575 u114 114) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),Z7716,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2393 126),(R (R Z4348 u91 91) u114 114)⟩,⟨⟨(R u71 Z362 71),(R (R Z5821 u109 109) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u62 Z1509 62),(R (R Z2771 u113 113) u125 125),(R Z5040 u124 124)⟩,⟨⟨Z691,Z6814,Z691,Z691⟩,(R u36 Z1831 36),Z3337,(R Z5272 u115 115)⟩,⟨⟨(R u28 Z979 28),Z7199,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2059,Z3803,(R Z5413 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5618 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1226,Z7851,Z1226,Z1226⟩,Z2491,(R Z4666 u124 124)⟩,⟨⟨(R u12 Z453 12),Z5961,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u127 Z1595 127),(R u127 Z2865 127),(R Z5151 u114 114)⟩,⟨⟨(R u71 Z746 71),Z6859,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1900,Z3545,(R Z5316 u91 91)⟩,⟨⟨Z1053,Z7233,Z1053,Z1053⟩,(R Z2159 u46 46),Z3861,(R Z5439 u91 91)⟩⟩,⟨⟨⟨Z247,(R (R Z5641 u114 114) u124 124),Z247,Z247⟩,(R u28 Z1343 28),(R Z2634 u59 59),Z4927⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6731,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u36 Z1715 36),(R Z2925 u128 128),(R Z5208 u91 91)⟩,⟨⟨(R Z805 u76 76),Z6880,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1962,Z3658,(R Z5343 u107 107)⟩,⟨⟨Z1084,Z7283,Z1084,Z1084⟩,(R u36 Z2244 36),Z4058,(R (R Z5477 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5764 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1409 28),(R (R (R (R Z2713 u100 100) u114 114) u115 115) u124 124),Z4976⟩,⟨⟨Z599,Z6762,Z599,Z599⟩,(R (R Z1814 u100 100) u115 115),(R u62 (R u57 Z3129 57) 62),Z5232⟩,⟨⟨Z895,Z7038,Z895,Z895⟩,(R u71 Z2016 71),Z3737,(R (R Z5388 u107 107) u124 124)⟩,⟨⟨(R Z1126 u94 94),Z7608,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u12 Z2261 12),(R Z4254 u91 91),(R (R (R Z5501 u91 91) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5584 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1203,Z7801,Z1203,Z1203⟩,Z2402,(R Z4360 u91 91)⟩,⟨⟨(R u71 Z366 71),(R (R Z5833 u109 109) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u62 Z1516 62),(R u126 Z2812 126),(R Z5054 u124 124)⟩,⟨⟨(R Z702 u94 94),Z6824,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u36 Z1835 36),Z3388,(R (R Z5283 u107 107) u124 124)⟩,⟨⟨Z997,Z7204,Z997,Z997⟩,Z2072,Z3827,(R (R Z5423 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5626 u109 109) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1239 57),(R Z2503 u128 128),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z483,Z6043,Z483,Z483⟩,Z1640,Z2885,(R (R Z5178 u114 114) u115 115)⟩,⟨⟨(R u12 Z765 12),Z6865,(R u12 Z765 12),(R u12 Z765 12)⟩,(R Z1921 u109 109),Z3568,(R Z5320 u91 91)⟩,⟨⟨Z1064,Z7258,Z1064,Z1064⟩,Z2177,Z3868,(R (R Z5459 u91 91) u115 115)⟩⟩,⟨⟨⟨Z287,(R Z5650 u124 124),Z287,Z287⟩,(R u28 Z1349 28),(R u36 Z2669 36),(R Z4937 u91 91)⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z6743,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,(R u36 Z1728 36),(R Z2930 u128 128),(R (R Z5213 u91 91) u107 107)⟩,⟨⟨(R Z810 u76 76),Z6905,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1974,Z3707,Z5348⟩,⟨⟨(R Z1098 u54 54),Z7381,(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u12 Z2249 12),(R Z4114 u124 124),(R (R Z5484 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5781 u115 115) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u28 (R u12 Z1414 12) 28),(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4985 u114 114)⟩,⟨⟨(R Z647 u109 109),Z6786,(R Z647 u109 109),(R Z647 u109 109)⟩,(R u36 Z1819 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z5239 u109 109)⟩,⟨⟨(R Z913 u114 114),Z7145,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u71 Z2022 71),Z3759,(R Z5394 u109 109)⟩,⟨⟨(R u7 Z1135 7),Z7628,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),(R Z4306 u124 124),Z5510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15656 ok15656)
