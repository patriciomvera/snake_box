import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s35595 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691617324) (lf 90117) (lf 90117)) (node (lf 100616656707747) (lf 963882482523619380) (lf 100616656707747) (lf 100616656707747)) (node (lf 40136939708425) (lf 1130525562998865952) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789224625) (lf 8560226109981379395658) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1206973497100812292) (lf 1671274) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941055131661) (lf 1008911882130030650) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513271052884099088) (lf 1130531063375659082) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 1720444884563640382)) (node (node (lf 7748434236364146507923) (lf 15034056860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320616) (lf 123159664312392) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6375956507) (lf 7453367386077380771848) (lf 6375956507) (lf 6375956507)) (lf 3473717)) (node (node (lf 158331889238032) (lf 810742495758942252) (lf 158331889238032) (lf 158331889238032)) (node (lf 35738356211759) (lf 1130493675819008012) (lf 35738356211759) (lf 35738356211759)) (node (lf 1908841) (lf 8781397866791225835556) (lf 1908841) (lf 1908841)) (lf 3539327))) (node (node (node (lf 1597603) (lf 12080463924) (lf 1597603) (lf 1597603)) (node (lf 2751782921) (lf 1144037462735044660) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745161) (lf 1130514568285077542) (lf 57730333745161) (lf 57730333745161)) (lf 2056439)) (node (node (lf 385035) (lf 15302656100) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 123157785428026) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 6272568599774962565128) (lf 14430150867) (lf 14430150867)) (lf 3482023)) (node (node (lf 10256632915856606773254) (lf 9150359772062875484200) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 125359359623268) (lf 12282388643) (lf 12282388643)) (node (lf 123710025179345) (lf 8781695088973470040072) (lf 123710025179345) (lf 123710025179345)) (lf 3260743)) (node (node (lf 2885984291) (lf 918836590108164140) (lf 2885984291) (lf 2885984291)) (node (lf 1581216) (lf 1130494775867523092) (lf 1581216) (lf 1581216)) (node (lf 16712016041) (lf 1071947978161766438) (lf 16712016041) (lf 16712016041)) (lf 123157383012404))) (node (node (node (lf 10000375941) (lf 105565599039546) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 1008911881861595190) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 138000520953904) (lf 130306155323533) (lf 130306155323533)) (lf 8523817079)) (node (node (lf 2214731789) (lf 837764099160358956) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1080976073640771648) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 7231862342004387381256) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 102814874558611) (lf 9150404808059149271080) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 1144037465016746070) (lf 34638307581975) (lf 34638307581975)) (node (lf 1603338648727339076) (lf 6494001593950499291158) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424613)) (node (node (lf 55528894341157) (lf 123159530799148) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 1130511268676403222) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 8560262121186212380714) (lf 15906480301) (lf 15906480301)) (lf 11275567144))) (node (node (node (lf 9740061023700435124228) (lf 125357211287616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 1080980471016194102) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 138004682096702) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 11879587985) (lf 102265050955834) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 1144037463540351040) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 7231889363602151653384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211559)) (node (node (lf 4228128799) (lf 1116985074618269736) (lf 4228128799) (lf 4228128799)) (node (lf 8120705065) (lf 1130493675550572552) (lf 8120705065) (lf 8120705065)) (node (lf 16040927459) (lf 7674737329858134196246) (lf 16040927459) (lf 16040927459)) (lf 3424627)) (node (node (lf 125906229502117) (lf 1008906384169156660) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 1130514567479771162) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856913489) (lf 972886377069330494) (lf 62129856913489) (lf 62129856913489)) (lf 100066832859176)))) (node (node (node (node (lf 286739) (lf 11543593004) (lf 286739) (lf 286739)) (node (lf 12282306727) (lf 1144026467618766900) (lf 12282306727) (lf 12282306727)) (node (lf 57730333745223) (lf 1130496975964553252) (lf 57730333745223) (lf 57730333745223)) (lf 1085498367650955440)) (node (node (lf 95118293049477) (lf 1835220) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 9150449853951027707962) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132506252353743) (lf 1130531063778312272) (lf 132506252353743) (lf 132506252353743)) (lf 140204511772910)) (node (node (lf 117108525670547) (lf 15034122396) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827363070096) (lf 125351439925320) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8523604047) (lf 8781532959386884407304) (lf 8523604047) (lf 8523604047)) (lf 3391803)) (node (node (lf 106113677910173) (lf 1008905284120641580) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823216705567) (lf 137998105034764) (lf 69823216705567) (lf 69823216705567)) (node (lf 66527500738633) (lf 7969786163542802956324) (lf 66527500738633) (lf 66527500738633)) (lf 12080021515))) (node (node (node (lf 1409359877) (lf 102266795671606) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 9372062981116543303732) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328513094792527882) (lf 1130531060959739942) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2056419)) (node (node (lf 1302673) (lf 17047486590) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1116994970223198266) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 7305586267904576503816) (lf 14430134419) (lf 14430134419)) (lf 3260681)) (node (node (lf 84023517546408279781031942) (lf 918833291304796200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 123159665344598) (lf 1482805) (lf 1482805)) (node (lf 123709958062288) (lf 7674611223571009454092) (lf 123709958062288) (lf 123709958062288)) (lf 3178833)) (node (node (lf 12013838499) (lf 918839888643096620) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1130512368053829652) (lf 4765294659) (lf 4765294659)) (node (lf 136905372803241) (lf 8560199068592405823526) (lf 136905372803241) (lf 136905372803241)) (lf 864791188308672523))) (node (node (node (lf 13221666949) (lf 117660227125306) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289445) (lf 9150449851752004452406) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062963875027697804) (lf 1130517867491098672) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523800631)) (node (node (lf 3288473609) (lf 1080958479038808108) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1026937276158738496) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8191093033839028895752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227927)) (node (node (lf 102265185853586) (lf 1008908582387138600) (lf 102265185853586) (lf 102265185853586)) (node (lf 1107986125593821334) (lf 1080989262411546724) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 128108474425509) (lf 7969759134248457289750) (lf 128108474425509) (lf 128108474425509)) (lf 3391851)) (node (node (lf 99517145063587) (lf 1144030865128407084) (lf 99517145063587) (lf 99517145063587)) (node (lf 1459205866317692932) (lf 1130522263792844822) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129856929871) (lf 7305793455477668479024) (lf 62129856929871) (lf 62129856929871)) (lf 12483526714))) (node (node (node (lf 756683911430455428) (lf 139650862661696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 9371909859828724056118) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1130522266879852612) (lf 14966989007) (lf 14966989007)) (lf 136905708437736)) (node (node (lf 1543675923) (lf 1080966175620202554) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 1116998268758081600) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043093) (lf 792708305369038856) (lf 136903762043093) (lf 136903762043093)) (lf 3195179)) (node (node (lf 4228112407) (lf 123159530766376) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 137997836599304) (lf 34638576050203) (lf 34638576050203)) (node (lf 16040927399) (lf 7969786161343779700768) (lf 16040927399) (lf 16040927399)) (lf 3424633)) (node (node (lf 8412526040113757855906) (lf 864790089333997620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98530627489893313900199942) (lf 1130531060154433562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657386792662138960) (lf 7969885260326791331908) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 13691584552)))) (node (node (node (node (lf 1204357) (lf 102266661453876) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1080980470881976372) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 1130525563267301412) (lf 57729796874309) (lf 57729796874309)) (lf 811059)) (node (node (lf 774704907479523460) (lf 16644735096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119232770189) (lf 1080966172667084858) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 1130531064717836382) (lf 132506252353681) (lf 132506252353681)) (lf 3187075)) (node (node (lf 117110136348821) (lf 136354475507832) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 136347495776328) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862863) (lf 7674755336560062316552) (lf 140202833862863) (lf 140202833862863)) (lf 3277119)) (node (node (lf 123705863938193) (lf 7084369473998944649260) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251522628260181950494) (lf 1130517865075179532) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66528037642281) (lf 792724798043455526) (lf 66528037642281) (lf 66528037642281)) (lf 868363))) (node (node (node (lf 2483134469) (lf 14228570166) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 8412553067204515938358) (lf 57727112224777) (lf 57727112224777)) (node (lf 13691871426) (lf 1130511270018580522) (lf 13691871426) (lf 13691871426)) (lf 1859763)) (node (node (lf 1433735) (lf 139653278580836) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1026926274868215872) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 6051225685288554807304) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 963857191810515078) (lf 9150395800859894513704) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134152566751396) (lf 15034122346) (lf 134152566751396) (lf 134152566751396)) (node (lf 1859683) (lf 7674737324360576057356) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 15235080355) (lf 864785693569187884) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 1130534358286712852) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098538) (lf 1044928579018145834) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 864793387331960843))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (node (lf 1044931881915957412) (lf 116561924243510) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5436465227) (lf 1130534360165761072) (lf 5436465227) (lf 5436465227)) (lf 16712130775)) (node (node (lf 5436219409) (lf 123157383184436) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1144030866470584384) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441649815) (lf 6494001586253917896712) (lf 119311441649815) (lf 119311441649815)) (lf 3244315)) (node (node (lf 88521223348365) (lf 8412580081105698816040) (lf 88521223348365) (lf 88521223348365)) (node (lf 3691421737) (lf 1117024657037197418) (lf 3691421737) (lf 3691421737)) (node (lf 130307766132901) (lf 882787994900611094) (lf 130307766132901) (lf 130307766132901)) (lf 3309935)) (node (node (lf 125906229436579) (lf 1080987067414872108) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 1130491477735243802) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503584177088541343790) (lf 8191237171017337569328) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 1736860))) (node (node (node (lf 92368641532038) (lf 15301640264) (lf 92368641532038) (lf 92368641532038)) (node (lf 102816082649251) (lf 1144037462869262390) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 1130517868967493702) (lf 16040714443) (lf 16040714443)) (lf 2089211)) (node (node (lf 10403094675) (lf 123158188490816) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 9372062987713613070400) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159866687700) (lf 8191147077034557440008) (lf 123159866687700) (lf 123159866687700)) (lf 3391789)) (node (node (lf 10805829783) (lf 123156577468456) (lf 10805829783) (lf 10805829783)) (node (lf 1414162721943142426) (lf 1130517864806744072) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16577847495) (lf 7674737335355692335136) (lf 16577847495) (lf 16577847495)) (lf 3219847)) (node (node (lf 8412526040113757855876) (lf 864790091615698996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393151171) (lf 1130496975696117792) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192107241) (lf 8560226106682844512324) (lf 132507192107241) (lf 132507192107241)) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 14228553780) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 9371909858729212428340) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1130500274633703462) (lf 57729259970569) (lf 57729259970569)) (lf 2056437)) (node (node (lf 918828892453707908) (lf 14362165334) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577741) (lf 123159530913850) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 6124949611188743929864) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3260675)) (node (node (lf 954862087519248530) (lf 1144046257217454192) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 15034122444) (lf 12550840499) (lf 12550840499)) (node (lf 1008928926440472734) (lf 8781587002582412951560) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195205)) (node (node (lf 1008894837821505680) (lf 819749697295401004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 35738356162593) (lf 1130534357749841932) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016101) (lf 8560081975002093977638) (lf 16712016101) (lf 16712016101)) (lf 864785690750451719))) (node (node (node (lf 9463472261) (lf 12214681654) (lf 9463472261) (lf 9463472261)) (node (lf 7046766601) (lf 864791188845625398) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 1130522265135022122) (lf 114912724082829) (lf 114912724082829)) (lf 2007269)) (node (node (lf 1695919) (lf 139654620758136) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1144019866924679232) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 7674566185375712411656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211535)) (node (node (lf 3959676955) (lf 918834390816440360) (lf 3959676955) (lf 3959676955)) (node (lf 1499191) (lf 125358553514084) (lf 1499191) (lf 1499191)) (node (lf 15369789603) (lf 8191048005539336503318) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 1351717) (lf 1116987273641525292) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1130494776001740822) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 7674737340853250474026) (lf 16175177933) (lf 16175177933)) (lf 1116998269764829248))) (node (node (node (lf 1368199) (lf 13691781184) (lf 1368199) (lf 1368199)) (node (lf 1044931881915941000) (lf 963886880704348214) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302214727) (lf 138002668585022) (lf 5302214727) (lf 5302214727)) (lf 17114783927)) (node (node (lf 14026940557) (lf 100066027978806) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 9150548936441364922432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 7453232278088559411208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277089)) (node (node (lf 87971467526284) (lf 9371810772940340330536) (lf 87971467526284) (lf 87971467526284)) (node (lf 8120623145) (lf 1130484879457419272) (lf 8120623145) (lf 8120623145)) (node (lf 9003074085041039229092) (lf 999881586957074454) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457393)) (node (node (lf 99517145063557) (lf 9150666019036560490540) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 1130500273828397082) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718415) (lf 891820483057057854) (lf 17114718415) (lf 17114718415)) (lf 16644276344))) (node (node (node (lf 352267) (lf 17046683720) (lf 352267) (lf 352267)) (node (lf 102266125508770) (lf 9372026953419035902006) (lf 102266125508770) (lf 102266125508770)) (node (lf 8781650092566125297862) (lf 1130534361642156102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16779215084)) (node (node (lf 12013723795) (lf 14228357192) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607913) (lf 14227947592) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354476007636) (lf 891787497708175368) (lf 136354476007636) (lf 136354476007636)) (lf 3211569)) (node (node (lf 14966579351) (lf 9150611973642008690728) (lf 14966579351) (lf 14966579351)) (node (lf 1126002723126591642) (lf 1130534357481406472) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1071984269831225510) (lf 6494001601647080685604) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3408255)) (node (node (lf 10846892702916925472774) (lf 123157382496308) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 963883583311200390) (lf 1130512368859136032) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507191877809) (lf 8781695121958818873412) (lf 132507191877809) (lf 132507191877809)) (lf 139649252048936))))) (node (node (node (node (node (lf 155653) (lf 14228488236) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 123158993993780) (lf 11342766243) (lf 11342766243)) (node (lf 48933703852103) (lf 1130531060557086752) (lf 48933703852103) (lf 48933703852103)) (node (lf 1085498367919587536) (lf 8560262142076933308496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887652990688889487364) (lf 16107798640) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 8412580091001303466042) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716465226540187664) (lf 1130534361910591562) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1720444884563509310)) (node (node (lf 1220629) (lf 13691486314) (lf 1220629) (lf 1220629)) (node (lf 8855234388183685070992) (lf 1117010363385823304) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1558297153620230170) (lf 7674728314962298044424) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3178809)) (node (node (lf 1297071879269629968) (lf 918833291573231660) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823350956087) (lf 1130494775330652172) (lf 69823350956087) (lf 69823350956087)) (node (lf 66528037642341) (lf 7969759141945038684196) (lf 66528037642341) (lf 66528037642341)) (lf 1278087))) (node (node (node (lf 873787397950718084) (lf 131953475846196) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046766631) (lf 1116991671688314932) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1130517866820010022) (lf 1663051) (lf 1663051)) (lf 2023651)) (node (node (lf 647179) (lf 1835114) (lf 647179) (lf 647179)) (node (lf 1062944631225090188) (lf 1144037463137697850) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 6493929528659879837704) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 10256777031044682629126) (lf 6715425583125804515368) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 131956429389936) (lf 12282388627) (lf 12282388627)) (node (lf 123710025179297) (lf 7231799293808627335180) (lf 123710025179297) (lf 123710025179297)) (lf 3293511)) (node (node (lf 2886000675) (lf 837764095804915756) (lf 2886000675) (lf 2886000675)) (node (lf 12953452704) (lf 1130496974890811412) (lf 12953452704) (lf 12953452704)) (node (lf 136905372803301) (lf 7305793449980110340134) (lf 136905372803301) (lf 136905372803301)) (lf 1116991672695062580))) (node (node (node (lf 11074117765) (lf 12482838586) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 8412580088802280210486) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886822541) (lf 1130511270421233712) (lf 130305886822541) (lf 130305886822541)) (lf 8121147479)) (node (node (lf 3288473613) (lf 94568469561388) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1117004870659801152) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 7305649318299359805448) (lf 48934106488855) (lf 48934106488855)) (lf 3178773)) (node (node (lf 86871888846994) (lf 9371765736944066543656) (lf 86871888846994) (lf 86871888846994)) (node (lf 100617260679318) (lf 136354475212906) (lf 100617260679318) (lf 100617260679318)) (node (lf 1603338648727339044) (lf 7453232285785140805654) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457381)) (node (node (lf 88253503491431971867082756) (lf 1026937274816561196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 891809487940730928) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 11544002604))) (node (node (node (lf 9740205138888510980100) (lf 12885770304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747488291) (lf 1117009268035223606) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 1130512371275055172) (lf 7449862223) (lf 7449862223)) (lf 8121032793)) (node (node (lf 14027071633) (lf 112162669559866) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849709) (lf 1026926275271098432) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 7674611221371986198536) (lf 1777753) (lf 1777753)) (lf 3227943)) (node (node (lf 2080595991) (lf 116561924128808) (lf 2080595991) (lf 2080595991)) (node (lf 1405158271735988264) (lf 1130494775062216712) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 15638225095) (lf 8560262110191096102934) (lf 15638225095) (lf 15638225095)) (lf 3252619)) (node (node (lf 125905692565637) (lf 819754095341912116) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 1130517866014703642) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 1044946171204288574) (lf 62129856913457) (lf 62129856913457)) (lf 102265856147496)))) (node (node (node (node (lf 548883) (lf 131952938975276) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 963886880570130484) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964745) (lf 1130500274499485732) (lf 48933166964745) (lf 48933166964745)) (lf 1085497268139327664)) (node (node (lf 112710479093893) (lf 15302557796) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 9371810782835944980538) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 1130534362313244752) (lf 132506252353741) (lf 132506252353741)) (lf 140204511772894)) (node (node (lf 117110136283283) (lf 14228357226) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 1080989262411497544) (lf 1466419) (lf 1466419)) (node (lf 123710025162959) (lf 7674737322161552801800) (lf 123710025162959) (lf 123710025162959)) (lf 3473723)) (node (node (lf 123705863954589) (lf 810742498040643628) (lf 123705863954589) (lf 123705863954589)) (node (lf 96111964126363120197550110) (lf 1130511268005314572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66527500738601) (lf 8560262117887677497380) (lf 66527500738601) (lf 66527500738601)) (lf 12214919222))) (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 7084387493895012302902) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455107) (lf 1130534359494672422) (lf 113813212455107) (lf 113813212455107)) (lf 2056403)) (node (node (lf 1433745) (lf 15301689444) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1144016568390074426) (lf 3288719399) (lf 3288719399)) (node (lf 963886882651390098) (lf 7453160220494521352200) (lf 963886882651390098) (lf 963886882651390098)) (lf 3293449)) (node (node (lf 118209782145171) (lf 954862088323760168) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557072917) (lf 117661972119638) (lf 3557072917) (lf 3557072917)) (node (lf 123709958062240) (lf 7969759128750899150860) (lf 123709958062240) (lf 123709958062240)) (lf 3211601)) (node (node (lf 15235063971) (lf 954868685662060588) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 1130514567077117972) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664621449384) (lf 8560262118987189125158) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 1116992772206690358))) (node (node (node (lf 13221798021) (lf 15033909306) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 9371810780636921724982) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062962225558880396) (lf 1130522265537675312) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986667575)) (node (node (lf 5435957257) (lf 1144008873822109740) (lf 5435957257) (lf 5435957257)) (node (lf 35737416622121) (lf 116561118314560) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441748119) (lf 8560027915313891016712) (lf 119311441748119) (lf 119311441748119)) (lf 3277079)) (node (node (lf 88521223397525) (lf 837761896781660200) (lf 88521223397525) (lf 88521223397525)) (node (lf 135252212498582) (lf 1117018059967381604) (lf 135252212498582) (lf 135252212498582)) (node (lf 130307497681093) (lf 792716001950433302) (lf 130307497681093) (lf 130307497681093)) (lf 3441003)) (node (node (lf 125905424130211) (lf 1008923975818592300) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940559313576148996) (lf 1130525562327777302) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856929839) (lf 7453367408067613327408) (lf 62129856929839) (lf 62129856929839)) (lf 12886179904))) (node (node (node (lf 79174032212100) (lf 1671240) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 123157516992566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 1130525565414785092) (lf 16040730831) (lf 16040730831)) (lf 136905708437720)) (node (node (lf 1812111379) (lf 1144016570403504186) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 1144019866924957760) (lf 106114751766697) (lf 106114751766697)) (node (lf 136904298930391) (lf 7231916385199915925512) (lf 136904298930391) (lf 136904298930391)) (lf 3244331)) (node (node (lf 6375596055) (lf 116559507701800) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629418) (lf 1130511267736879112) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15637995687) (lf 972865486348337184) (lf 15637995687) (lf 15637995687)) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 954868686198931508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027628456416746422278) (lf 1130534358689366042) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1657386792662138928) (lf 8560181070686570725444) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 14228455464)))) (node (node (node (node (lf 1335429) (lf 105565196386356) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 1117009267901005876) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 1130531060825522212) (lf 44535120437257) (lf 44535120437257)) (lf 679987)) (node (node (lf 918820095555379332) (lf 17047388286) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 130303739125925) (lf 1116994970222919738) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670284) (lf 1130534363252768862) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3195139)) (node (node (lf 117110136283269) (lf 139653010391166) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840803) (lf 1117024657037197384) (lf 3959840803) (lf 3959840803)) (node (lf 140202833862815) (lf 8560199052099731406856) (lf 140202833862815) (lf 140202833862815)) (lf 3350935)) (node (node (lf 123708011454621) (lf 954863188103839788) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 1130522263121756172) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 7231916401692590342182) (lf 62129453998121) (lf 62129453998121)) (lf 16644104312))) (node (node (node (lf 4630618117) (lf 117659958689846) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 837769593363054646) (lf 3288670217) (lf 3288670217)) (node (lf 13826089154) (lf 1130512369530224682) (lf 13826089154) (lf 13826089154)) (lf 1728691)) (node (node (lf 1695879) (lf 16643981418) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 105560230395968) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 7674539163777948139528) (lf 119311307415701) (lf 119311307415701)) (lf 3260685)) (node (node (lf 963870385950048390) (lf 6863008542915004121128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134152566751380) (lf 131956429455472) (lf 134152566751380) (lf 134152566751380)) (node (lf 7181475939) (lf 8560262104693537964044) (lf 7181475939) (lf 7181475939)) (lf 3424599)) (node (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1130488178931875862) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545428901930) (lf 7674728333653995716650) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123157785034759))) (node (node (node (lf 581639) (lf 136351925076026) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 963882482657837110) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465223) (lf 138001863180350) (lf 5436465223) (lf 5436465223)) (lf 16712130743)) (node (node (lf 9731940489) (lf 837769596718497846) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1008923977160769600) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 747672309095251976) (lf 118211661586583) (lf 118211661586583)) (lf 3178785)) (node (node (lf 87971467575444) (lf 864783494545932328) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120623157) (lf 1144046255204073578) (lf 8120623157) (lf 8120623157)) (node (lf 128108474179749) (lf 891795194289569814) (lf 128108474179749) (lf 128108474179749)) (lf 3375473)) (node (node (lf 99517413531813) (lf 1144037462198173740) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 1130493676758532122) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114734831) (lf 8781532981377116962864) (lf 17114734831) (lf 17114734831)) (lf 14362574934))) (node (node (node (lf 92368641532036) (lf 868424) (lf 92368641532036) (lf 92368641532036)) (node (lf 837765199746654370) (lf 1026920777712959542) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 1130522267014070342) (lf 14966972615) (lf 14966972615)) (lf 2056379)) (node (node (lf 12013707411) (lf 1026926278626541632) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 14228750408) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570708) (lf 8560081958509419560968) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3457325)) (node (node (lf 14966595743) (lf 1080987067146436648) (lf 14966595743) (lf 14966595743)) (node (lf 137451504287914) (lf 1130522262853320712) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040648871) (lf 7969885240535582031904) (lf 16040648871) (lf 16040648871)) (lf 3416479)) (node (node (lf 1368103) (lf 9150449850652492824628) (lf 1368103) (lf 1368103)) (node (lf 13893165251) (lf 1130500274231050272) (lf 13893165251) (lf 13893165251)) (node (lf 132507192107185) (lf 8191327254005001420868) (lf 132507192107185) (lf 132507192107185)) (lf 11275157544)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 123157382774836) (lf 3288670247) (lf 3288670247)) (node (lf 57730333810761) (lf 137999849865254) (lf 57730333810761) (lf 57730333810761)) (lf 2007267)) (node (node (lf 253969) (lf 131955757547606) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 1144030866067931194) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653840) (lf 630578718783406088) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3293443)) (node (node (lf 954862087049461892) (lf 7084324435803647606824) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 14228750442) (lf 12148170915) (lf 12148170915)) (node (lf 1144037465621446814) (lf 8191327221019652587528) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162439)) (node (node (lf 1008911880453079184) (lf 9371765739143089799212) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362477601) (lf 1130485979774369812) (lf 4362477601) (lf 4362477601)) (node (lf 15638241449) (lf 891803990382592038) (lf 15638241449) (lf 15638241449)) (lf 819754097288069172))) (node (node (node (lf 10000343173) (lf 131953610063926) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824421) (lf 918839889314185270) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 1130525563669954602) (lf 112713566560397) (lf 112713566560397)) (lf 2007253)) (node (node (lf 927837191354318982) (lf 864783497901375528) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449600047) (lf 116561924325440) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 6125057697579801018376) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244303)) (node (node (lf 3959644179) (lf 954863187835404328) (lf 3959644179) (lf 3959644179)) (node (lf 4228309031) (lf 139652204839018) (lf 4228309031) (lf 4228309031)) (node (lf 1859779) (lf 6125057705276382412822) (lf 1859779) (lf 1859779)) (lf 3514795)) (node (node (lf 55528357404707) (lf 116561924161580) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 1130496975025029142) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 7969885246033140170794) (lf 16175177901) (lf 16175177901)) (lf 1144019866924613643))) (node (node (node (lf 1630343) (lf 14228652096) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 123159530881078) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 138003205521470) (lf 6375989323) (lf 6375989323)) (lf 2023639)) (node (node (lf 10805715081) (lf 1080963976596946998) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 9371909865326282195008) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 7674593206973476683784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178789)) (node (node (lf 1302559) (lf 116559507423272) (lf 1302559) (lf 1302559)) (node (lf 4362510377) (lf 1130485978969063432) (lf 4362510377) (lf 4362510377)) (node (lf 9003056068993060733092) (lf 1071939182068744214) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3482023)) (node (node (lf 125906229469349) (lf 9372062976718496792620) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839618) (lf 137999044558874) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114718383) (lf 936856480001851454) (lf 17114718383) (lf 17114718383)) (lf 17046929534))) (node (node (node (lf 614411) (lf 1736908) (lf 614411) (lf 614411)) (node (lf 102266259726498) (lf 864793387868880954) (lf 102266259726498) (lf 102266259726498)) (node (lf 1712209) (lf 1130517869235929162) (lf 1712209) (lf 1712209)) (lf 2089087)) (node (node (lf 14161207443) (lf 15033663560) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 131955623329864) (lf 132503030800529) (lf 132503030800529)) (node (lf 778315) (lf 936823494652968968) (lf 778315) (lf 778315)) (lf 3244337)) (node (node (lf 999887088878043286) (lf 1116985074618548264) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738356244535) (lf 1130485979237498892) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108013066850189478) (lf 747687702258040868) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3441023)) (node (node (lf 10846928731713944436742) (lf 1080962874132201524) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535120453701) (lf 1130514567882424352) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057856721) (lf 7969930297422576746566) (lf 132507057856721) (lf 132507057856721)) (lf 98967589650476))))) (node (node (node (node (node (lf 286725) (lf 117659287601196) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 112162266497076) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874311) (lf 1130534359092019232) (lf 57729796874311) (lf 57729796874311)) (node (lf 1085498367919587504) (lf 8560289168072744091736) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 95118293082253) (lf 16644669560) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 864793390150582330) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 1130522267685158992) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884026638398)) (node (node (lf 1243022085866012676) (lf 131955086819440) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8855301943827497320592) (lf 136354475212872) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (lf 3277113)) (node (node (lf 1297071879269629968) (lf 954862088592195628) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823216705591) (lf 1130496974353940492) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454227529) (lf 7231916400593078714404) (lf 62129454227529) (lf 62129454227529)) (lf 11275395112))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1144013269855191092) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 1130522264866586662) (lf 7181295691) (lf 7181295691)) (lf 2023635)) (node (node (lf 647199) (lf 16107962480) (lf 647199) (lf 647199)) (node (lf 1062946280693858444) (lf 9371972912422530613306) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 675614715057192968) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 10256777044238822162438) (lf 7084360464600666636328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 136354475901048) (lf 12550824099) (lf 12550824099)) (node (lf 123710025113761) (lf 7969732107153134878732) (lf 123710025113761) (lf 123710025113761)) (lf 3342663)) (node (node (lf 11208532131) (lf 9371783753541599313964) (lf 11208532131) (lf 11208532131)) (node (lf 12953452704) (lf 1130500273425743892) (lf 12953452704) (lf 12953452704)) (node (lf 132506789388457) (lf 7674728331454972461094) (lf 132506789388457) (lf 132506789388457)) (lf 837769590141796359))) (node (node (node (lf 13221601413) (lf 13691732026) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 864791191127326774) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963875027697860) (lf 1130512369932877872) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147447)) (node (node (lf 5435957261) (lf 112161730035756) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 963886881375436864) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7453223270889304653832) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 102265185861787) (lf 7084387486198430908456) (lf 102265185861787) (lf 102265185861787)) (node (lf 135252212596902) (lf 1117024664016584816) (lf 135252212596902) (lf 135252212596902)) (node (lf 1603336999258325028) (lf 7969741119849947774998) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 88255274414891845003001860) (lf 116559776137260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55530236715075) (lf 1130514567211335702) (lf 55530236715075) (lf 55530236715075)) (node (lf 1957999) (lf 972874282441359408) (lf 1957999) (lf 1957999)) (lf 12080873524))) (node (node (node (lf 79791760605864921497911300) (lf 131954281152576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1144030865799495734) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130514570298343492) (lf 14027448523) (lf 14027448523)) (lf 1693419988264484952)) (node (node (lf 14027202705) (lf 123157785837626) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783081) (lf 9371972915721065496640) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882121) (lf 7969759126551875895304) (lf 66526426882121) (lf 66526426882121)) (lf 3260711)) (node (node (lf 4228112411) (lf 1117004869049188392) (lf 4228112411) (lf 4228112411)) (node (lf 11511308769138041061416) (lf 1130496974085505032) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 15638225063) (lf 999883785980330010) (lf 15638225063) (lf 15638225063)) (lf 3375481)) (node (node (lf 125906229436549) (lf 9150404814656219037748) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 1130522264061280282) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856716849) (lf 1071984262045827134) (lf 62129856716849) (lf 62129856716849)) (lf 105564391079976)))) (node (node (node (node (lf 548899) (lf 136350985551916) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 123159530864692) (lf 12282355879) (lf 12282355879)) (node (lf 57729259986953) (lf 137999715647524) (lf 57729259986953) (lf 57729259986953)) (lf 974947)) (node (node (lf 112711552835717) (lf 1736810) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292621) (lf 963872580610621498) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1130531064315183192) (lf 123709085556881) (lf 123709085556881)) (lf 140204511707358)) (node (node (lf 99516339626117) (lf 15033663594) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 1117018059967332424) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862871) (lf 7969885227341442498568) (lf 140202833862871) (lf 140202833862871)) (lf 3522875)) (node (node (lf 123708011454623) (lf 9150395803058917769260) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251527134608856825886) (lf 1130512367516958732) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731139051561) (lf 765703200279183398) (lf 57731139051561) (lf 57731139051561)) (lf 12886007872))) (node (node (node (lf 4630585349) (lf 12214403126) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 918836590779252790) (lf 2751766537) (lf 2751766537)) (node (lf 113263389532354) (lf 1130500274902138922) (lf 113263389532354) (lf 113263389532354)) (lf 2056371)) (node (node (lf 1695889) (lf 131956697071716) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 112163071524928) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 7674521149379438624776) (lf 119311307530437) (lf 119311307530437)) (lf 3178765)) (node (node (lf 118209782210711) (lf 1008905283852206120) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387137825643986964) (lf 1080981572541087830) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709957996704) (lf 7969786150348663422988) (lf 123709957996704) (lf 123709957996704)) (lf 3244369)) (node (node (lf 11476983971) (lf 7896071249239915102252) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1130517865612050452) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 8781695105466144456742) (lf 61030076604459) (lf 61030076604459)) (lf 1144014369366392843))) (node (node (node (lf 73735) (lf 125356808634426) (lf 73735) (lf 73735)) (node (lf 128104984289417) (lf 116560446947382) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062963875027648652) (lf 1130525564072607792) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114800375)) (node (node (lf 3288604689) (lf 112162266906676) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 1080980471687282752) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881991) (lf 8781388844198808289288) (lf 122610110881991) (lf 122610110881991)) (lf 3293463)) (node (node (lf 88521223397517) (lf 864783492264230952) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107986125593821334) (lf 1144039658134257764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 125909316706469) (lf 7231916392896497319958) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)) (node (node (lf 99517413499043) (lf 9150548925446248644652) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1130531059885998102) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574799) (lf 7674728336952530599984) (lf 69826572574799) (lf 69826572574799)) (lf 1278024))) (node (node (node (lf 756683911430455428) (lf 1736776) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102816082665643) (lf 1080987068085960758) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 1130534361507938372) (lf 13893198023) (lf 13893198023)) (lf 1121531563521933528)) (node (node (lf 1812127763) (lf 105563585839168) (lf 1812127763) (lf 1812127763)) (node (lf 97318390276241) (lf 9150666030031676768320) (lf 97318390276241) (lf 97318390276241)) (node (lf 136904298930389) (lf 7305703361494888349704) (lf 136904298930389) (lf 136904298930389)) (lf 3260715)) (node (node (lf 6375858207) (lf 1144030864859971624) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629402) (lf 1130512367248523272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16040878279) (lf 7305793446681575456800) (lf 16040878279) (lf 16040878279)) (lf 3473785)) (node (node (lf 8412526037914533249156) (lf 7896071253637961613364) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512367419398) (lf 1130493677161185312) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1657386792661942320) (lf 8560199085085080240196) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 12080185396) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1144030865665278004) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745221) (lf 1130534359360454692) (lf 57730333745221) (lf 57730333745221)) (lf 1666396739890462770)) (node (node (lf 918828891648401540) (lf 15034138710) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 1144016568389795898) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 1130534363923857512) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3227907)) (node (node (lf 810733704834072708) (lf 1117018062383415396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959840787) (lf 1144046255204073544) (lf 3959840787) (lf 3959840787)) (node (lf 140202699579599) (lf 7969930263337716285448) (lf 140202699579599) (lf 140202699579599)) (lf 3547567)) (node (node (lf 123708011454609) (lf 1008906383632285740) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592305) (lf 1130525561656688652) (lf 4362592305) (lf 4362592305)) (node (lf 66527500509225) (lf 7305703377987562766374) (lf 66527500509225) (lf 66527500509225)) (lf 837761898727817256))) (node (node (node (lf 2483200005) (lf 15033876534) (lf 2483200005) (lf 2483200005)) (node (lf 7046832169) (lf 8855274924974350483510) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1130514568553513002) (lf 114912724082885) (lf 114912724082885)) (lf 9224480056518695862450)) (node (node (lf 1433759) (lf 17046683754) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1080969471201968192) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 7231844327605877866504) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293453)) (node (node (lf 963870386419851398) (lf 7084369471799921393704) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1098977826827436180) (lf 136354475966584) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876195) (lf 8560262109091584475156) (lf 1876195) (lf 1876195)) (lf 3473755)) (node (node (lf 15235113123) (lf 9371810775139363586092) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1130491477466808342) (lf 15235326147) (lf 15235326147)) (node (lf 1630361895557480490) (lf 7969876238833885413418) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 102263641948218))) (node (node (node (lf 1122439) (lf 139650460008506) (lf 1122439) (lf 1122439)) (node (lf 1044928033423917192) (lf 123158994010166) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6376005711) (lf 138001997414462) (lf 6376005711) (lf 6376005711)) (lf 2089207)) (node (node (lf 10805715085) (lf 864791194482769974) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 963875880487796800) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976533143) (lf 7231871349203642138632) (lf 122609976533143) (lf 122609976533143)) (lf 3211553)) (node (node (lf 87971467575436) (lf 8855301938875533361192) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362526761) (lf 1144050653250650218) (lf 4362526761) (lf 4362526761)) (node (lf 130307497435301) (lf 909809593067487254) (lf 130307497435301) (lf 130307497435301)) (lf 3408241)) (node (node (lf 95119098552453) (lf 1080958476085968940) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 1130494776270176282) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194319) (lf 7674737344151785357360) (lf 16175194319) (lf 16175194319)) (lf 1835164))) (node (node (node (lf 106507) (lf 16107044936) (lf 106507) (lf 106507)) (node (lf 95669055742114) (lf 9371972910223507357750) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 1130525565549002822) (lf 16040714439) (lf 16040714439)) (lf 2056429)) (node (node (lf 14161191059) (lf 105563586117696) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 117661971955784) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354006221012) (lf 8781442887394336833544) (lf 136354006221012) (lf 136354006221012)) (lf 3522861)) (node (node (lf 10671579287) (lf 1144037461929738280) (lf 10671579287) (lf 10671579287)) (node (lf 137451504287898) (lf 1130525561388253192) (lf 137451504287898) (lf 137451504287898)) (node (lf 1108016365787955398) (lf 8560262115688654241824) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3359103)) (node (node (lf 30239724216359) (lf 112162266218548) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036163) (lf 137999447212064) (lf 14430036163) (lf 14430036163)) (node (lf 132507192074449) (lf 8560262135479863541828) (lf 132507192074449) (lf 132507192074449)) (lf 131952670539816)))) (node (node (node (node (lf 1335443) (lf 15033860148) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1080987067951743028) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 1130511269750145062) (lf 48933703852041) (lf 48933703852041)) (lf 2007251)) (node (node (lf 385041) (lf 136353804124246) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 1008923976758116410) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 6051207670890045292552) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 954862087519248516) (lf 954857690277183528) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170899) (lf 136353670594680) (lf 12148170899) (lf 12148170899)) (node (lf 1144037465621381278) (lf 8560262102494514708488) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3211591)) (node (node (lf 1335331) (lf 7084387488397454164012) (lf 1335331) (lf 1335331)) (node (lf 12953452704) (lf 1130488178797658132) (lf 12953452704) (lf 12953452704)) (node (lf 16712081641) (lf 909818389160509478) (lf 16712081641) (lf 16712081641)) (lf 864790093561856052))) (node (node (node (lf 11074084997) (lf 136351656640566) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 954868686333149238) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 1130531061228175402) (lf 130306155323589) (lf 130306155323589)) (lf 2007221)) (node (node (lf 1187857) (lf 123156577878056) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 123158994092096) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 6272631650169745866760) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3260687)) (node (node (lf 10404224882845061103626) (lf 7896026211044618059816) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228309015) (lf 123159664476246) (lf 4228309015) (lf 4228309015)) (node (lf 1859747) (lf 738672806421889046) (lf 1859747) (lf 1859747)) (lf 3375461)) (node (node (lf 55528357437477) (lf 1144026467081895980) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 1130500273559961622) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 8560226092389193351210) (lf 15906676941) (lf 15906676941)) (lf 15034122375))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 1026937275487649846) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 138003608223806) (lf 7449731147) (lf 7449731147)) (lf 2023607)) (node (node (lf 11879456905) (lf 1144014371380248630) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 123158188081216) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076770979996205891734) (lf 8560036922513145774088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195173)) (node (node (lf 2214846491) (lf 1026913080728682536) (lf 2214846491) (lf 2214846491)) (node (lf 8120705077) (lf 1130488177992351752) (lf 8120705077) (lf 8120705077)) (node (lf 9003074083391570215076) (lf 7305793441184017317910) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359091)) (node (node (lf 125905424130181) (lf 7084369478396991160372) (lf 125905424130181) (lf 125905424130181)) (node (lf 954875284410613892) (lf 1130511268944838682) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1144046262788145326) (lf 972885277557686334) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 94569274638376))) (node (node (node (lf 1155085) (lf 14362968150) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 918839889582620730) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 1130522267282505802) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 69826438225983)) (node (node (lf 12013756563) (lf 10469851208) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 136353669906504) (lf 132504104607889) (lf 132504104607889)) (node (lf 778267) (lf 972852292208803848) (lf 778267) (lf 778267)) (lf 3309873)) (node (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (node (lf 35738356244527) (lf 1130488178260787212) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365787725990) (lf 7453232293481722200100) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3473791)) (node (node (lf 10846928735012546469894) (lf 1116991671688036404) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 48933166964805) (lf 1130517866417356832) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057856689) (lf 8560226107782356140102) (lf 132507057856689) (lf 132507057856689)) (lf 100067101294636))))) (node (node (node (node (node (lf 548869) (lf 15033794604) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 1117004869854494772) (lf 11745435815) (lf 11745435815)) (node (lf 44535120453641) (lf 1130494776941264932) (lf 44535120453641) (lf 44535120453641)) (lf 1085498367919390896)) (node (node (lf 112710479126669) (lf 14363033686) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 8855301948771138011194) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132505178595533) (lf 1130525566220091472) (lf 132505178595533) (lf 132505178595533)) (lf 1148555360443678942)) (node (node (lf 99516339626131) (lf 136353133330552) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497287824) (lf 139653010145352) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8523604055) (lf 8560172030501967134728) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 158333969637392) (lf 7896017206044386557996) (lf 158333969637392) (lf 158333969637392)) (node (lf 69823216705583) (lf 1130500272888872972) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454227497) (lf 7305703376888051138596) (lf 62129454227497) (lf 62129454227497)) (lf 12080021511))) (node (node (node (lf 872488965) (lf 139650057355316) (lf 872488965) (lf 872488965)) (node (lf 3288670245) (lf 9150666023434607001652) (lf 3288670245) (lf 3288670245)) (node (lf 7181262915) (lf 1130525563401519142) (lf 7181262915) (lf 7181262915)) (lf 2023603)) (node (node (lf 81605370723245044590002182) (lf 16644833400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1080966172667363386) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7231799291609604079624) (lf 14430134467) (lf 14430134467)) (lf 3227913)) (node (node (lf 10256777044239291965446) (lf 810740296735686696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 139653010784382) (lf 12550824083) (lf 12550824083)) (node (lf 123709622460577) (lf 7231889365801174908940) (lf 123709622460577) (lf 123709622460577)) (lf 3293515)) (node (node (lf 11476967587) (lf 864785691287486508) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 137998641905684) (lf 1597507) (lf 1597507)) (node (lf 136904835899561) (lf 7674737338654227218470) (lf 136904835899561) (lf 136904835899561)) (lf 864791193073483830))) (node (node (node (lf 11074183301) (lf 14228602938) (lf 11074183301) (lf 11074183301)) (node (lf 97318121808009) (lf 8855301946572114755638) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 1130514568956166192) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800663)) (node (node (lf 2214731785) (lf 94568469839916) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 123159530963008) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 7674584199774221926408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 102265051635858) (lf 954865386858692648) (lf 102265051635858) (lf 102265051635858)) (node (lf 135252212596886) (lf 1144050659827368056) (lf 135252212596886) (lf 135252212596886)) (node (lf 1603338648727093284) (lf 8781397859094644441110) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 95119098552483) (lf 1080980470345105452) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530236715013) (lf 1130517865746268182) (lf 55530236715013) (lf 55530236715013)) (node (lf 69826572574827) (lf 999895880608235568) (lf 69826572574827) (lf 69826572574827)) (lf 12215091254))) (node (node (node (lf 9740205152083120300038) (lf 136352327729216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 90067113590792198824411146) (lf 1008923976489680950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 1130517868833275972) (lf 14027448519) (lf 14027448519)) (lf 1121531563521933528)) (node (node (lf 1204243) (lf 102265051234362) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 1080969471202246720) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709622509781) (lf 8560054936911655288840) (lf 123709622509781) (lf 123709622509781)) (lf 3309863)) (node (node (lf 6375596059) (lf 963886879764824104) (lf 6375596059) (lf 6375596059)) (node (lf 1405189058732654632) (lf 1130500272620437512) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 16040927431) (lf 8560262112390119358490) (lf 16040927431) (lf 16040927431)) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 837768493851426868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1130525562596212762) (lf 1630279) (lf 1630279)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665)) (lf 11274879016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100067638165556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 116560313008180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 1130514568150859812) (lf 48933703852101) (lf 48933703852101)) (lf 974899)) (node (node (lf 112711552966797) (lf 16107864176) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577771) (lf 102261695512634) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178579089) (lf 1130534362850115672) (lf 132505178579089) (lf 132505178579089)) (lf 3162371)) (node (node (lf 117108525670533) (lf 131956428996720) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 131948912394312) (lf 3959857203) (lf 3959857203)) (node (lf 123710025162911) (lf 8560181037701221892104) (lf 123710025162911) (lf 123710025162911)) (lf 3244351)) (node (node (lf 106113677893777) (lf 6863008545114027376684) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251527134608588390430) (lf 1130514566540247052) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66528037642313) (lf 8560054953404329705510) (lf 66528037642313) (lf 66528037642313)) (lf 1835143))) (node (node (node (lf 1409392645) (lf 13691699254) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 7896044233139708969014) (lf 7046766629) (lf 7046766629)) (node (lf 13826097355) (lf 138000118300714) (lf 13826097355) (lf 13826097355)) (lf 1859795)) (node (node (lf 1302663) (lf 136354743648356) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 116561118036032) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 8781325793804024987656) (lf 119311307530389) (lf 119311307530389)) (lf 3195149)) (node (node (lf 819742003734659206) (lf 8855247895680004816936) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 125359359688804) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709555343520) (lf 7674728317161321299980) (lf 123709555343520) (lf 123709555343520)) (lf 3342673)) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1130525562193559572) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098570) (lf 7969786166841337839658) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 864793387331960839))) (node (node (node (lf 188423) (lf 12483117114) (lf 188423) (lf 188423)) (node (lf 792726454291169416) (lf 123157516714038) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 1130531061630828592) (lf 1695823) (lf 1695823)) (lf 2040055)) (node (node (lf 5436088337) (lf 116560313417780) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 1117009268706312256) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 6272640657369000624136) (lf 122610110881943) (lf 122610110881943)) (lf 3195163)) (node (node (lf 86322065875085) (lf 954868685393625128) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362526773) (lf 9150666049822886068324) (lf 4362526773) (lf 4362526773)) (node (lf 130307766132933) (lf 7305703369191469744150) (lf 130307766132933) (lf 130307766132933)) (lf 3285391)) (node (node (lf 125905692565667) (lf 9371909854331165917228) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1130534358420930582) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324303) (lf 7969876242132420296752) (lf 69826438324303) (lf 69826438324303)) (lf 1671324))) (node (node (node (lf 92368171745412) (lf 1835080) (lf 92368171745412) (lf 92368171745412)) (node (lf 102815948431523) (lf 1117015865104990262) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1130514570432561222) (lf 14966972619) (lf 14966972619)) (lf 136905574121688)) (node (node (lf 10134659219) (lf 963875883843240000) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833321) (lf 9372026958916594040896) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867454570708) (lf 7674638242969750470664) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3309867)) (node (node (lf 10805829787) (lf 1008923975550156840) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814563866) (lf 1130514566271811592) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15235342503) (lf 7674728328156437577760) (lf 15235342503) (lf 15235342503)) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 1008911881727377460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664488512300269574) (lf 1130494776672829472) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657386792259289136) (lf 7969930296323065118788) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 15033761832)))) (node (node (node (node (lf 1204359) (lf 13691682868) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 8855401024664405458996) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1130496976098770982) (lf 48933166948361) (lf 48933166948361)) (lf 2023669)) (node (node (lf 918828892453732493) (lf 125358687682646) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577765) (lf 112162669150266) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360118928) (lf 6051162634893771505672) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3252619)) (node (node (lf 954848892909928580) (lf 131951865233514) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282405043) (lf 1144050653250650184) (lf 12282405043) (lf 12282405043)) (node (lf 1144037465621446862) (lf 8560226073697495678984) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178821)) (node (node (lf 864779649745649808) (lf 8412535047308448284716) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4362592289) (lf 1130531059214909452) (lf 4362592289) (lf 4362592289)) (node (lf 16175145189) (lf 7674638259462424887334) (lf 16175145189) (lf 16175145189)) (lf 837764092583575559))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 9371783759039157452854) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 1130517867088445482) (lf 130306155323595) (lf 130306155323595)) (lf 2040053)) (node (node (lf 1695903) (lf 136355548954736) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1116998268757803072) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 7305631303900850290696) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162383)) (node (node (lf 1269787) (lf 819747495990444072) (lf 1269787) (lf 1269787)) (node (lf 134152566636692) (lf 139653010849918) (lf 134152566636692) (lf 134152566636692)) (node (lf 15369789635) (lf 693636810148102166) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 116559775858732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1130493676490096662) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 8560172049193664806954) (lf 16175177957) (lf 16175177957)) (lf 105560230330375))) (node (node (node (lf 1237127) (lf 12885491776) (lf 1237127) (lf 1237127)) (node (lf 1044931881915957384) (lf 1144026467752984630) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449747535) (lf 138002265882686) (lf 7449747535) (lf 7449747535)) (lf 17114783959)) (node (node (lf 11879456909) (lf 112162401124406) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 8855401031261475225664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571270) (lf 7305658325498614562824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244321)) (node (node (lf 86321998758028) (lf 9150449844055423057960) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120705079) (lf 1130480481410842632) (lf 8120705079) (lf 8120705079)) (node (lf 9003074085041039229124) (lf 972859988790198294) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3441009)) (node (node (lf 125905692598437) (lf 1144008871808679980) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311429) (lf 1130496975293464602) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194287) (lf 7969885249331675054128) (lf 16175194287) (lf 16175194287)) (lf 15302099044))) (node (node (node (lf 221195) (lf 16643981384) (lf 221195) (lf 221195)) (node (lf 102266259734699) (lf 1144014369366818870) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040845519) (lf 1130531063107223622) (lf 16040845519) (lf 16040845519)) (lf 2007277)) (node (node (lf 10403111059) (lf 1144019868938387520) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 15034122312) (lf 106114751733905) (lf 106114751733905)) (node (lf 136354476007638) (lf 882780298319216648) (lf 136354476007638) (lf 136354476007638)) (lf 3178801)) (node (node (lf 14966579355) (lf 8855464068462118993960) (lf 14966579355) (lf 14966579355)) (node (lf 137451504222362) (lf 1130531058946473992) (lf 137451504222362) (lf 137451504222362)) (node (lf 1108016365787955366) (lf 6272640672762163413028) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 116560312729652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430101703) (lf 1130511269347491872) (lf 14430101703) (lf 14430101703)) (node (lf 132507192074417) (lf 8781623064364780814404) (lf 132507192074417) (lf 132507192074417)) (lf 136350717116456)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 1117015864970772532) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 1130512369261789222) (lf 57729796874249) (lf 57729796874249)) (lf 2007219)) (node (node (lf 253963) (lf 139652339056726) (lf 253963) (lf 253963)) (node (lf 1062946280693907620) (lf 9371909862027747311674) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 712787) (lf 6124994647185017716744) (lf 712787) (lf 712787)) (lf 3350935)) (node (node (lf 1237015) (lf 774711501998358568) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 123159665279062) (lf 12550856883) (lf 12550856883)) (node (lf 1144036915261587614) (lf 8781623031379431981064) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227975)) (node (node (lf 2617548835) (lf 837764093523214380) (lf 2617548835) (lf 2617548835)) (node (lf 1581232) (lf 1130491477332590612) (lf 1581232) (lf 1581232)) (node (lf 16175145129) (lf 972868784883220518) (lf 16175145129) (lf 16175145129)) (lf 116560313245748))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 7896071254737473241142) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724033677) (lf 1130534359763107882) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 1140957193) (lf 819749700650844204) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 112163071803456) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (lf 3293455)) (node (node (lf 102815008792731) (lf 1008906383363850280) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691307031) (lf 1117015867252473942) (lf 3691307031) (lf 3691307031)) (node (lf 1876069) (lf 6272640665065582018582) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 55528894308389) (lf 963886880033259564) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235375299) (lf 137998776123414) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 8191327239711350259754) (lf 15906676909) (lf 15906676909)) (lf 123159664312331))) (node (node (node (lf 40134926016521) (lf 15033958464) (lf 40134926016521) (lf 40134926016521)) (node (lf 58827026571307) (lf 116560447225910) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 138004279394366) (lf 6375989319) (lf 6375989319)) (lf 16577650871)) (node (node (lf 14026940553) (lf 864793393506025530) (lf 14026940553) (lf 14026940553)) (node (lf 97318524526761) (lf 1080987068757049408) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061472918) (lf 8781397851398063046664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162407)) (node (node (lf 2214846487) (lf 1080956277062434856) (lf 2214846487) (lf 2214846487)) (node (lf 8120606761) (lf 1130491476527284232) (lf 8120606761) (lf 8120606761)) (node (lf 9003074085041038983332) (lf 7674728322658879438870) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391859)) (node (node (lf 99517413499013) (lf 954863188640710708) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 1130512368456482842) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974385) (lf 936857579513495614) (lf 1974385) (lf 1974385)) (lf 98967321215016))) (node (node (node (lf 9887652990688889487364) (lf 1835212) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 954868686601584698) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 1130525565817438282) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1720444884563640414)) (node (node (lf 14161240211) (lf 136349911810120) (lf 14161240211) (lf 14161240211)) (node (lf 7084346957107568115856) (lf 139652204838984) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 614427) (lf 7305793433487435923464) (lf 614427) (lf 614427)) (lf 3391797)) (node (node (lf 1297071879269629968) (lf 6715425585324827770924) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823350956091) (lf 1130491476795719692) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108016365385072806) (lf 8560036937906308562980) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3506559)) (node (node (lf 10846928735012479320070) (lf 116561924227124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 1130522264463933472) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057660081) (lf 8560262136579375169606) (lf 132507057660081) (lf 132507057660081)) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p35595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ac606a8eb09f6310fc04a47758eee1dd47494faf97ae16b45f04fad807a01ba7d5c21b18413ea610d8bd49c5338a45ae4fa78436309a7d2c6710cea389423b860b0bb93e8e11a8c909f4300f40354f9f8c52188433885dd0b3e15ea7cec46b01753e6e15482ab182d3e5e23b851c9f1f013c7cc82a91d723e3c63a8b751f2e32427ccc04f16ca30f46198f97881a019a7c7c45f08b62db47c78c6e9f2b00ec0374f7588be116c7ba4f938452301a7c8c0cd16fd3dfe0538edf0dd13d967bf8f65170939a601e8e689f1f3da401380609f1b30d47338c329f173da47c4c02701013e1e0d181fe9f0b04845dd4f838192030c5ab4f81842608745b04f7f850a0a046044f7d8dae3dee3b186a69ef32dbc7338b6c9ec7014410e8f629eef11742308f759842399c60f4f73809e029c78981289ee319c425f84c50a3e309a7b7c0d1014d3db631486210aed1c1e3bb87069ed70ec42264f018192030c7808ec916ad3da6733842f171a10e46384f67819a03245af4f6584fe2e027b1c02900c13c8679080829ec31dc43574eb99d720b627afce0f0e793d766388f33190d3d6e5c68f3317293d6602180909eaf00e4754426980f201440d18f3f04d21b843b886e89e233c443714f5583260e92799c4731e653d4e0ae80a701023d4635b876f0d593d3e01c80909e9b015c7a5c06b1e9300e401d81569d931194764472588ba1184637469f8e4a1a5e053869f0d811a4605386b70d761a4434b86a30e3e3c1e78380649e8f029c1f586bb0ec61c7a7a2c29104ed198e61e866318713d0e0288053183d3d060ce827a9e7f068c0fc4f3d875a0fba79dc3ad1e7313141f74f338ce23cca79bc01d04f53cd67788bf29e67135428f4f3188ba1184797cc471cce3112796c03b1c7d3cae7338c749e531b240904f2797be399c5f04f2381b63c8a792c06100060482717c03d1c5d1a7634e80a69e4700f40364f218d5e3c7e3b886f880e700ec06d80729e3b3c4c0534f0f9e1e029a78dc7630d913c66066839b1d752566338895312b2171c4aa4f178fea171c3fc4f1580b201b2789c6c91e231d8c35d4f0f8d7a39540904f0d846608d45bb469d8d7e0b6c34e86fc9e1708cc5ae4f0982c6059c5e54f07800e0faa782c5ad17893c0e03b807917ad3c0606880c916e13ac60a88eb08e07013c195836302421c0c77fc76f0d8d3bf60308efb814e3ad675a86a29df319cc0d6827a9def0e4c0bf4ef59cbe0b5a0f8c6711d663aec6458eaf03e13bce0b181209de3053476b4eef847a01b2776c05500d13bae1528ee9834e09ea773c0d507493b963388e67087610e463c8c6d1916014c22983a907f63b84649846f0a3e12fc7164ee38ede1c6a770c45300a6059c05386b70d221ca423e4edf8ee21ae276ec07905520e6c0668edb82fe029c75a86d29db300e40364ed78ce6051276ac6910d460182769c0ef025d3b460fb8ecf8d961d3c3724ecd82420184363876f0d453b2e01c806a9d9310e42174ec78d9a068c0fb869d0dcd3b160c9852c9d871de43a4c7730e913b063398ebc83e3389464941e983d2004c0f84ebf834607da75ec0f702913aee16b8eb9814e3ade37b8eb58ede1ada759c0d105ae1bdc34886b7014e11442298eac9d6301040484eaf88be116c756cc791cce320a755c1a5041d126e24d868080df015403747598966046a350c6a10eb13aa6069806a9d4f19043408e119c221992752c0150042079a751c03f1c4d3a86069806c9d3f036c0344e9d83b6399274dc67302913a6623985289d2f174c344466b8c7613a433541b1835e06c431a4e958c7619e2749c6410d051bfe3b986fe9d2318f418b83329d1f194c74346678c6e199a746ce4f00453a2631b84a109d23a22745c6490d053a2608884b69d0f18dc33547618ec21852742c6710c9a1a22741c333008e07aa740c6370b3a193c33446678b3a199a73fc1930a5d1cc63bb87309cfb19cc1ba8377064a09d273dc2fd05d202ea73cc0870322055273bc1b51ceb0b1413a461b8c52186c33c4e73858609d2738c5bd07a61112737c67f093717a43ba87770ea5124e24980ad093539b631c84b49cd7004400f83dc86f306a40d383789cd30154125806e9ccf11b41db84329ccb18f41984e6381de0452730ce611a2a10146864e619cb2345c2048d0a9cbf1b7c3b786f686f319cc1bc4e5d8ce219e272dc0ad016e066272cc41b0806343a72bc7211cab1d3c3654e5386320cc2728c0b30045393e0d481ab0c69393602d846d07f1392e23784329c930154071806a9c8f036c0b881969c8b03d42554e4382e61462720c451090138fe06d8e3d80aa01aa71dc6711c4a38a271cc0ef022d19be31b866e9c6f18dc326866a9c6b11a424c4aab8ce219cc5554e338b56193c3354e3180aa0374123806c9c5f0154125806c9c5b0fa423e8e2b8e36137e3b7872889b3137c31284d89c532dbc2808b748a37196c26d442d876210b228bc51b016e145a713c05501be01b2712c1730a4a11a428e4e2380aa037c035442d886a11942164e2188ce0fe230ec4a7095218cc30e83311c3f07940e880229c3b0b1413b4e1b835a09ca70cc7670e7f1dcc39f4e178c56187470ac5c10cf1384e07a80ff02a538463b28e0f8eee1dd2706c4a3094a008a2e5c5c90b96029a705c31106f60daa704ca6709ca293a703c2d1050d) (ReplayFast.packedGroup 6 0x28940a480f106652ba614a8158944b09a41a88820936309a41aa88388ed31dac3b4498b8d7e029a189cbdb1d822efa134c7f304bb19cc12e833106263b045128c41177e013c4c58bf502be26c405a80b702ee31741348c2f04f63be40108c1b08660aac62b807b08b63c62134c0cd0ce201e41548ae918c217742ef8eb904d2117c60d8b3d8ae63152574c46316a926c67608a25177e262c5fa815f009e31043398149028a007400b801f01e205645748c2f13622cf46308b55089e11747dcc43318ad2d5615480791e312cf65df86210c562d54235847708ea31742968c5509c2131459e4b558ce219d405d85dd01b2167c30549b1988230bc15480b90866315c4d882c704d2306a4d8cc41185e0aa403c89b118c12ba67608bbf02be013c33989f104f6023c05c82a7058a10bc6308c5700f626c622e8f18931728945748ec1177e013c62086710ce605bc0a48ef1003a007c0788b89174e01d4061802f00fe1abc3b886b90df2262c13d80b9054e0b1421982d918c2315c2f2845d18b2029c712816b18b9262e30c862d0c4219d415089b1068e0ccc4cc834f13152ba6620867307260e8c0b781491de200740788b89174e01d4061802f00fe1abc3b886f905ae0a9c1548a7384f630ba512cec114e62894554c62d0c420d1a539c62d0c420d1c362c3930ce61e043628aaa944b0e7c404c6731011288e2f28aa693c7139c25b49d78ce219cc4d189d706fe26c2189c33113c60c4c5ea49e384122f645ed8673073e0e54404c78115090c4e19881f3073e0cc45ec8bdb0ce60c4c5ed862d0c420d143c0468380a219cc75f81f71e822f5a198c25d0d060cc45ed880905d61e0431686211f9520261988bdb0d0618b4310867113ae0e147e589988f0319c43c0837b070a2baa3c0c67114ee0dfc52243319d820cc41758808866318b431083470d0619c43c082ef13ae26644d8837f06622efa3c0c62d0c420d1c34186190c5219c433a8781148a2b9c5758385177e0cfc60d823b048619a42ac8c5f15d2160c57147818c5a18841a386830ce21e041bf837b14ed1e063168621068e2efc41c83318c3218b4310833f069e0d5c60d823b04860cc451146838c3218b431086731556268c1758a850d063b041a38a3307062efc19f834f1836279c11d83308e1b15dc2bd84750bb91a0e3418bda84bb097421446c5870628ca341caab0c3218b43108673070628cc1a2823b04860cc433489e706ba2aa2214c673109d0c4e1ca8a8484bb1b142148bdb1d822efc027827d13e230bc12e89e318363afc37387390d9a3f0c1898e9b02b605dc62e8507024d0c4e21486c517b63b045df804f04fa27c4617825d13c6306c75f86e70e721b347e183130e1a1c543c080e7024204940b586470d05278e13e89f1185e3b043168621068e278c620839f050229145c4839b1f8a2fd24f1c6190c5a18a433a823b04863034198855913c6070453946c5885228947608bbf1f722d543624fb99d820cfc5df4f4f98ae117463049f18ce63d3a362cec1177e013c13e86190c4219cc60d89f1181a08f40d2823f04762da413c866918823edc61780c9050201845c486a51f6a1dc45d386c501d23ee41a7835315d127c613e86190c5a19cc0dc833113e23a6c05a8277185e0a0c5c48fb5174e0cac41049f18c5a18640dc833104fa1884339801d01e209e45d38c2f065609fc4f88c4106ae090c511c66914452d5613e8673067e0e841cf8c1b02de0b9411d8ef104ee30345c48283185d28965ed842984fa19c43398a2508520e141bd8aeb16aa2f5c13b82bd073d2d5613e86731d822d547a7c27904ee007405a8e9a96ab0cf45dd4429944a18b431084291d820d1c41c442984fa19cc5eb842916a7067413c43139e9e28941b8831306220c3c2148ec11f860dfc76086190c5a18843398347148a278c1d08333169b05bc393c0f1029110a613e86710cea19cc5eb827904ee004c01081a7035a02ac05c82a7057a0b142198bd317aa2f645f58be1050a01440fb807b08ba2df437380950e721afc393842907562f7421f8be30c0e03442f280a707122d4a512cfc716aa28941bf8b4d0c5a18847e6823b068a20e27e6c62d0c420e7c7e58a44969b09f430c862d0c422f4c1418b7d06622d347e5c20906892d3652289e307420cac7588b9c944b19c453b8fcb17a609fc5ec86190c5a18a431086710cea0d141988243144a15640e08b4c9f9718b43108671068a08ec5ec839f072a2baa5aacfc70ce20e141bd8aeb16aa0e7c11d8fc986762f525aac6190c5a18a4338867517a6399451281c1169a15642d3835316a93f1e7e383850ce222d27e3cec11f860dfc760862d0c4219cc1a38a45074205bc0a2819314d53f160b78ef09f8718b43108671068e29da7a7c36d06de0c54188830f04ba3d3a7ddceb107493d3e7dd8f4e9f8309fc5e94fbf8072034c71e4f4f84fa2f6c5b48fbd17123b045df80d31e9e05345fa815f1f6a2e9c02781210d8e1b2c3b7874f0d861b947dc8ebf006a306c11e8c0c9f7b0a0c1408c0d048e31027ddcbdb1f7a2fd40b78ef1171202fc7dd4fbd818e3eea760c1751d813eee7db804d00c21a8c352876f0ee21b7c3628ebf18363ee45c482830502303411d8c409f733ed40828ba69f6b19cc7da4fb78ce6009c0148b89174e3ed6078814f028d3ece188838506d9)) (q (ReplayFast.packedGroup 6 0x7cc1a6816f02ee02dc05a86710cfa30142ee85f920822ff4296841f149d404e0b7804d1f6e2fd406380610d523dae3a7903283eb04dc3c88211042e08940fa8f6b181a40c462f4f6b816a02a410881f5060e05bc10b8225206a0284760862d0c4207cc1a68177009a404c03c81a320421d3c8218f6b207e3f4c608504382de40cc820cc030bee30127b5c16f0422085c1129035026e1e4405a80b702ee0284760862d0c4207cc1a680a903ea0c1c80981a300f219d42d6903f18fe324421784330c023daa81fc2b70142056c02684632023029c80886baa07b2fec7338bf8a0671b640ad8180a02719c48098ff31876410461e50138ce2304460985f70c0240fc60a41f582de084410b8225206a0284760862d0c4207cc1a6817702b602dc05a804d0ce219cc1c981f5056e40cc81e8c09182227c413d82f3033a17748098c150cfa0e3a81ec16f02ee19c47f98c3b187a40f4820c5f70c0230fc81fc52d0cfa29c281ecff302b602dc05480b50ce20c0c2ee8295187e2e14231867d00ea40ee053838f20731af43a78710a06f2fc47f98beca06b02a405a80c7017e032c5f68c0316fe2ff414a8601060540ce15b80a102de05dc0ad80b7016a013433890210e9e1b64388838f0f623004601867d200630123d8c15b02fd07d6050816f02b601345fa8c0d018e3fcc61790210e9e1b640bf40a1826e1e440b7817702b602dc05a804d0ce21ec41a080a117ea3174108821d042e08940fa80c71882303462f8ff3185e01e481883932066177463084630b5a029c62b86bb1cce10cc3b18c55074e1c7c79c50338bee31842318edaa0633fcc61780b7015202d433a83071fa617dc3008c610b5a315c512c42f1ed610ca3d8c1370f2205bc760804d0ce219cc5da8bbf018e0adc51283a31dee08741cc8eb50f620e143dd4eb59d8205bc5da8bbf073205dc5e5902702b602d43388673014e3aec35b827d0ede27c437b8bbb05ba09842ef8eb5151540be5e38ef9179d28967608a2516f6009c0bb8bcb204e2efc15b816f176a031c0ad804d016a40ac05386b70ede1b4c35186ad01520184108817f00fe0e4c816c27d05fd289676081771796409c5df82b702de2ed4063815b009a02d481580a70d6e1dbc36986a31f6a2e6c01480610422085c5db8a251eb140ae03c8075177640a61468b7aa04f116c22f8bc51cce2f0a050c16f016a01341a08fb717ea031c03086a30d4a1dbc3b886b70d8e1abc81180a105560ac46208c2f13e20a3413e807f1711408e0b78bf5018e05dc62e815b009a408c5d380e90246131462a8e6718ae01ec812c45b014d408e0b78bf5018e05dc62e815b016e01347da8b8900ea029c22d845508be3e2c62b4ef798820d045de4a2582de3b040ad8bb7176a3bdc51250218562068c80c501f83464076090901b8d961d3c80cc6e503fd3c6e076816300f20da41a0813d1fd23c6c36850178d8a2a1276fc00f014e3b7c34946ef8d7e099c39c86eea02b19cc6058ee91859404e38790118ec61b8c0ff5009a0122faa7f9c1a71fe5403e38f83e8a01b13442bf500b80ae05e42678130a0130da461f50078866311a146c673051a09da802c671089e3ddc61582c1200717dc2ee50019ea2029a7ffc6b9014d3ff6053848309be1ada7fdc2c10c053f1606380bf17de3f145c14ff981d603a45ea8ec117713fde6168ff586d231027f9c673051609e27becf7d02fd1c3631486210ce21c327f8c36902793fb602680bf1fd93fbe05482fe9fdb01fc0318feb9ef61ac27f4c0ed02413f9e1b482669fcb01645744fe380f2099a4d8c9b1014d3f762ea86290c4219d47ee4fe18ce60afc17f80a901ae05147efce9b01e205627eec57508ce180a7ecc6750ce63f4615282a31f9b0af413d4f0b8ce63f3a384c7730e112aa602680c702be05fc0908f1b0dad1e461348ec115521ed2134c2690f222f647858fcd173a09a41088f948f233f345ce826904221e4402a803b01ba01b23c8cb5d0f6a18b431083470f6a18b43108fd91fa23f345ce80ef00ae2f6c02682690ce219cc45a884f0f220e1c1c48fdd074208b411c80e102e22f4c5f481310176011c0d284bf089e39441f883a717be15a41f78beb0e3e19f43b18be70d76389405380cb17c53f763da8fdb8c5a18841a24fd197b619c43398fd09fb30afc1a24fd78e721ad27eacbd31fa7035c14a82fe9eb3035c14a8f588d2f1a5c3974fd1916a213c1bf88629f9f06b4161827a9f9b040c7e6826904221864310882106be0cac4598bd30cd239a45ae822117aa06942cc856b03da2f7c439804b08022f727e6c6190c5a0cca7e3c6ef001e3f0e39c869a9d6b3b0433880b702ee17745e5867d179d3aae15f820e96ab101c555c0a71d6a018a4f3c011007205640a349b18e9e1af23dac7b513ce26c2550c0db0745279e3388839070a22d23dac9b10d8a20243398aab0f6a2d547558bb313ce03bc097817102f22f9c33e8beb1f862a824f1c6190c56278a7e1c671074614b4160846b1df317e42ee4eab8ce6239c7608b550ce62aac4d886c5101219c44f380f102963a6c1d180b5016e05dc5e5867d179e2a842ee85f90a59279e33986190c5a3aac19989e69d5719cc519835104d12d563398a33067a26c2574c2bf1d55289605a80a902de2ba417f49b1907226c443186190c5a19cc5ed83a102de) (ReplayFast.packedGroup 6 0x318c1cc82810832269a1c3c6210c5601e403a807b170a30d47c68e671d921314270852d0f7d097e8258f0b014607cc0b781771d82056c026825f185e2fc40638387014e1aec3d8876300063ca21c3cf0b016e02d431086710ce618ac15d82ad187e30b42ee85f90ae614b42708c33098a2d041c38a9c8f6305bc7858bf1018e30bc05480b5009a1adc3b786ad0d461b4c03087b104220e4c1cc8c2d05fe414c13e807e84bf3e3c05181f302b6013412f80031f6e04841598f1c9f1f05bc02e80c71ece02fc7c78bf284bf05bc02e825f2026097c82a816f02b6013405386b720a61dbc82786d3050206045f9505585660aa4620425fa09607cc09b879102de05dc760815b016e02d402686210ce219cc315825f1f1e414c05382b3056a099463085dd0bf215cc29684e118aa131454e5053814607cc0b7815b009a1aec35e87630e9e1b2409080e9206641465bf8fb5173d3e3e09b879102de02dc05a8671018e032c5fe8b7f1d923e3c5fd425f826e1e440b7815b009a02fc827827d04be029c35b876f0d46018410883a11fc1413e05f904b014607cc0ad804d00fe1ac435787630ee21b2435c8127014e1314826c2b3056a31542b98c60a0973c2c0b7817702b6013462e8c011876031c03c82b32096029c35b876f0da60e5c3d8504b9e1605dc61d8079016e02d4338903518fe399c2198c750762114c2308c6b190e324c01684011d9217745ca85f91fda0a0462640a383e605dc051833d18b940d622c845d18ea15cc64943818b5a31fa051c0a102de056c05b80b5009a19cc0518fc518362fbc7ba90230cc6305c4f8827b04fa00840d38433180e308403d83810ee21abc03f8b83051a30641cc82ad04523aea1c0c6b90daa029c1c0817e8cc702848118f7503e6306c7e281370f22056c05b80b5009a19c403c82b3014e1adc35d876f0ec61a8c38f8663184216b461585dd1e76307c2b38c2900c2018c11b841f183217e46115023804e00a45c18fb517413dae026802d0832018a331c0a11eea07cc05b804d1cce10cc60f83a7076213141f484011839028e05b80b50ce23c2c33180a308b6118c22a845f1d5e3e342ee85730ad231bc63b8c71085e3da421a85f9004e318c622841905023fb2331cf0b03e605bc0268f6b0e361c7c390876f0ec61d3c35686a30d761b2c331802b206a2fd46179023018e0ad40308c61046215a462f5049857630fa81ac33d03e53e3e2d68ef91809198e0f98663067a3032331c1f31e1640d47b587210e9e1b2c38f87630d761c6c3b786a30d5a0ce409b879102de05dc0ad80b7016a02bc02e86710cea06941078211047608fc331904500f616b478385dd0ae6177c305847b067a2fd48118c41018e097c7c750479e1619d42ef86050ae630cc6228bf918aa0acc0648f8987320b72331c1f3026e1e440bb8ec1016e02d431486210ce219d43158e6709c215d42ee860b0cc63b242628b8d00ea02fc7c45045867a315a331c6750c1618643108669016e19cc2178ec909160a8427b889d1092201413086629ed707cc0268f6b067a3ce605b8c571cce10cc62a83a71e71410e2628a9e9ed73c2c0f981370f223dac2d69035867a30ba7b5c1f3009a3cec7838573067a3152783c33d18c107ce05081370f2205bc0bb8ec102b601345dc8bb5177e2f2c78580c7204e2eec03c82b3014e1adc35d876f0ec61a8c38f8f6b067240d45e285ad179e15a47838bcd03e608dc5de5035816e0134733843317860e9c1d88bc1205710041f54f6b9d8205dc5e59027177e02845dc8f0b17760acc0b78bb5018e056c0268079014e1af43a787110d761d8c38f86b70ede1a8c7b58f07179e19f41cb838e9e0f01342b9856917862f342068f069ed73b040bb8bcb204e2efc0508bb91e162eec159816f176a031c0ad804d00f2029c35e874f0e223dac5de8399046e0e3c5e6867d0ad22f3a7b5c2111d8205dc5e59027177e02845dc8f0b17760acc0b78bb5018e056c0268079014e1afc39c87510d7a1d3c38886b70ede1ca405b80b50ce23dac5e785690bba15cc5e685df0bf22f0c5e3840d09053dae0ad80a9016a19f42e8838f0bbe07d61c9830683e7084476080a117723c2c5dd81370f2202dc0578ae91d562edc010823108662f345e285690b5a2f3a050c16f02ee3b040ad80b5009a02840fa8bb5177e2f2c06382b7204e07cc81580a70d761d8c3718f41042e2edc7f98f8717753d0605a86731d7e07dc7a08bba83e73b040fa8bbf056e05bc5da80c7014218b431081f3069a04dc3c8804d07462ef410e83990f523ad20fac16f00ba07d47b59013818e3d9c5f94f6b83ea02840b780b5009a404c10e821717e640547b59020a02702840ad9013056e1eb2766c0b50ce63afc0fb8f4117e11eb60268f250e721b9c0fb8009000a3b320fac0a102ee056c05a804d0ce607d480982b7206a1eb479287390dce3afc0fb903f9e8230ea792c04d0d561b34792503583ea404c15b80a102de056c05a804d018e02fc5bf8fb5051a2e7c5f880e91d7e3b3e76781208f5b07d480982b7014201343d6874f0dca07f2818c4631d5d1eb60fa9013056e0284760862d0c4207cc1a681370f2205bc0ad80b7016a013433890332062250c3d6903505de177453c8c050b963c4678881fca06b19c43398a3713e2266c1308bf0a0630284760862d0c42))) (q (q (ReplayFast.packedGroup 6 0x28cc80c89329f8b056c05b80b50ce609ec13b802104fa10cc75d845d18fd07c602682b7068208840648e5f000201dc050815b016a40847e281f10cfa118c81d5039a072029a0f8c67303e2402413e82769cbf02dc05a86710bba177c72f81fc80030adc050815b016e02d43388ff50d061b9c36f86e30e721dbc3b186bf0d561bdc387838f0cfa2fac2ee85df00022f6406482dc800302dc33880b50bba02840ad804d0bf217dc5f18be90196115420f80a700020192809cf8f044202845ed8f8f023e404a829c2b9009a0324827c0a70d761d8c37181f8a0970aac05b80b50ce217742ef81f91cbf397c16e503384f62fc27eac0a11faa40cc5ed503782e62fd2819cf8f0442047c7ea8f8f202718b4310834d067e404a3afc7730ebe1852809ca7302b60134819901303ed40ce05b80b50ce219d433982ab05620ae46208c2f18c209ec13b828d0bba00842fc82ef0866112449c5021809a056c76690138dce1ce48094fd59f1e047c3168621069a3f5280cc15b016e02d40fe86e70e721afc05384250b9e31fc6498e671f3d404e3668fe89faf01fc7eb86e6928719c4339894306fe24ca808c07706820adc0ad80a9016a01340b98fe90d961d3c37286ed1d9a084410e821717e640dc17f81a306d209f413350058c020c1a7fcc6c91fd13fd65f3817317a13f561a086711f8a0dfc41f4fc58ce620a27c7c1f317de05cc61380b501422f5405b86731f8a3e3c60b4fc581422f5408f8c1b06d218b4310834d0ce60cf44144f8f84f600842198f1b8a02308212fc04d042e07ee015806083e707cc050825f03f63c6c5ed41fb82b6097c7c7866303e6031c15b87ad042208940fd8f1b014202d433982771e06056c054804d17b22fa45eb8303034618042fb8be317d6115c80841fb9f1e056c12f80c7056e1eb410b86630c4207cc05080b7016a18a43388f1b0f222f645e98ff303f60bcc2ee8beb1f5e399c2bf4f8f84be02840f98bd51e3703b455446b386d20e2a12fc33f04bd1a3e05b80b50ce216742ee44c39ef61bea165c0ed00ee2a7409e41f3818e047c050815b015201341c981f305960d045ed80770d66130c5398f1b18b21a3c0128027005600b45c48c0d18a6024c7ac843b1dee315c10e82ab08a23bee77d80668d1f02845ed80ed00ee031c0ad80b7015e013403186a30ede1a3c363800f02460e9c25f843318ae0eb41fc8c549e37130c7c780a9004a009c0168b891e36314a7c7c0c702b6013403186a70ec61b5c0c04a73816a19cc0ce81a314e5130e0be811f014205ec3388f8f18b2130c6298401082e315462d84cd0a42145a7c7c407083a3e3c62a84cd18b5130e0508bdb01da05f408f817b018e056c02684c31f37048c78ec6c70ede1b4c0c04f1b887e024a261c0b7015e19c425f85170a42316c2618f1b18a91ace050867106822f6c076817d023e05ec063815b016e02bc02681810dae1d8c35386c90d66048c25f85171f1e31642908c5b0986105c78e4f8f816e02bc20384131e3b31546298f1b875e0fe2359c17d014205541a08bdb023e031c026806300ce00ac108821d0d663bda54ec6cf0ee21b540c042cb83e6097e19e8c1a83e70e4c063811f0142056c02681f303f62f5403b8fe90d8e1b2c3b7874f0d5a1a8c35e825f014e0b2c603802b045a0182165c0c7015201341658061004a009c5c18f59012230641488f9a859702845ea80770726031c05480b504220b2c60c8f5905fe2e0c13e837d804e01fa12fc62d0c5218841a68c1b07321b142128c1918424014733857a83f7031c050815b016e02a405a867504be198c1be8bd90f2207ec5e98ff317ae0ac43d68211044a0c1c5f486010bee2fac5128fae83f7031c0ad804d042e067c79287390dce07ea1bec15b0cc6097c063804d1fd21b1c365876f0e9e1a8c372837d170e2a74013821700c1198e063821d05561eb21bec04d02b63fa4365874f0dca1b1c3b786a30d5a097c063866306fa031c05480b5009a084410b822505fe0c1c13e8f1b20320ae43df85f7187a3fcc6094f1b80ee02d4339819d000a09ec03f8b848f7f30fc7f98c148cc701340ad8fe90d961d3c810425f82b602d4026825f1fd21b1c365876f0e9e1a8c37286630422087410b8a9d051a3f4c3df8c08953b02d480a87bf83460ac40ff41f3872605f4050815503e6097c03b817d01420554026815b04be3fa4363876f0d461b2c3a786e50cc6085c10e82110d921d8c36880ed016a04f43598ff520291ace05a828d1fa6302478d8c0c8cc7031c026837d80c200140fd425f818e02840ad80b504be1eb415582b117b20a345eb425f814202d4108821d042e3f545ec41f382fa02840aa80c7023e056c05b804d17aa01dc0768fe90d8e1b2c364876f0e9e1d8c35186bd0da204f40f98c211cce10bc764843b183e308c60e8407005a018a0f9c07702b618b4310834d18361b141be80a3884a029a050c15b016e02d4339817702de02840f980a304be3f1460d8c2717de408c3318c1713e209ec13e80210866308403d87bf07323064819828d0e9e2e0c359807e8f7f408c7e2817f15521b647fc874f17421acc7da87b180fe2e0a12fc1f302de05dc76080b7016a19c433a8f0b20960e1c12f845b08c6115422f8eaf1f1a17742b4857318ee2fe462a8c7118de17e42178f691d9210d41d182a1188a) (ReplayFast.packedGroup 6 0x19cc000869717ce300403b80c7207a40cc81f8c4d0732412c0ce81a3204d40fe05b8671016a177431486211e8217e42bd8c871cce114463f503d8d2e000c0f8821d044a31347a08c90a067056c05386bb0ec61b8c05a8673209e3cfc81f502784f630ea34bc231016e02d40f981710142056c0268673204e1a5c5e880c71e4e405413d8021033a10cc827807b17c140567818bd70346413a793c45b08be3c9a34bd027046202dc05a8671000617740f9817102b6013403b86971d6e3bf4827845b08be40f277ec0c901962fcc2fc8bfc9d6f02d4339819d034640ca34bc077204e000411880b7016a19c400185dd02b6013431486210ce6031c34b85810af60f9c7338eb7033a00140d1827b1f1a116c77e4eb78bbe413c0fc845508b61b7c63d876f0bf21bdc7c48c468d2f031c03b9027000208c405b8671016a000c2ee85df02b6013480a90530d2e029c1cc8eb705b9414e05a867308b6117c8148399209606740d1827b1f1940a662785671889409e05b8671016a000c2ee85c503e605c4050821d044a40a481d9015189e031c2fa869708aa312234bc0a1000640ec03b823102b6013434b9026a0772f647a08be8a05341045f95027816e19c405a80030bba177c80a8c4f0ace17d46228c49080e120a80ac6290c423d042bd8e670a023202000c231000607cc0b881f10002056c026831317ea29cc62e8077018e400c827821d044a31047a08c5ea007116c22f8c571cce3152118c0b70ce202d400185dd03e605c40f880a10ce608c415b82ab056230bc62082771e820a342fc82ef18be05542968225117908c605b8671016a000c2ee81f302e207c4050867318360acc1568c17183209dc7a0828d1fe617e41778c2902aa301c29682311179000e00187bb8f760ae415d8c1a8f7730ac15b8c608007400c0f9817103e202840ad80b5009a19cc3dd8c2b17d630146308c931d5e01dc05386b70ede1a8c0018c3f04f6069c12f8c149e370be41d1400381422fac03b815b009a3abc05386b90ee21b3c05b8369027a000c2808c831cce10cc63c83b11ea631b45cc84011d923b8464547bba00607c405087bb184e31745f38f1b18760da480a845d08c23cae7958c7ea02b3c6c61d81a301422f9c03b815b016e013405386b90d761dc43b186e90e3e09ac2d6901398fe399c2198c75074e0ec48158c6a9e3702845f3807702b602dc05a804d0ce609ec010819d034e10cc6088c7f042e117482747bba006056c0268463204e40a43dd8077014e1aec3b1871f20263c6c05a90532076087410b9014a0a702d4339819d04f6140461a503b88c6056c0268077209d40be2808c468f7707cc0b883a308c602840ad80b50ce219cc5ea8bdb17a22f645eb867d043a0e6413d87bb033a414a814d02708c602840ad807909fa2f545ec81a3043a414a813c463200602840ad80b7009a13f43c88bd5204e3c0c7d780a71cce10cc35d8bdf074e0ec43b18bdd0e3e40aa813c0a102b602d4026867304f60a347f9819d16fa2f4c03a9021842e413a80cc6290c420f9c2bf5013816e02d40268673084610cc01083a7076209ec618902b1f1940462808c56a00707cc0b881f10142031c05f80cb17a230045bf8bfd1d923b1e2808bfa83e707c400080a102b602d4026867317662ee45e5807703e6409c7638bbb04f6069c5db821720062f3c15c904f019202fc8148bbca00700040508bb303e22f2c05b8673016a3b1c5dd827b1772069c5db8217204e07cc03b815b009a19c42ee8fd5209e0adc5df4fd58192032c5de85f9178d3b1e0008bb9056207c45e5902701422ecc7638f8f8a022f12763c1f3016e0134733843317860e9c1d88bc108020fac39187390dce08840fc41f1800205e45dc81f1043a2ef41128bcd1e8202845d98bbf042e2edc7f98bbb06d207cc03b82b702e62ed4063815b009a3b1c5e786290c4209ac374857f0ee2399c35c8bc508ba029a7a0c0b7016a19c48014ec78c5218845e7857f0b5a399c5e241f1800205e45df8173176a0e5c0f846b588a2029a0f8c00102f22ee40f98bbf056e01340f881f883e702d4339819d034609ec5dd41f1809a00040bc8bbf01422ecc5dc8173176a031c0f88077056e18b4310834d02b602dc05a86710dce1b7c39c876f0d7e1bdc0f98ef707460b7440485df0b9617745e741f382f200040b98bb5018e02845d9807717722efc15b815b009a1b9c39c86bf014e1b8c3b1870f0dd61ad405b80b50c52188433881f31776068c1b4838d04d6173c5e785dd0bee17e42bd8bc71cce11445e241f3814205e45d9807702e62ed406380b50ce609dc146827d06fa2dea0f8c077056e056c05b80b50ce219cc7a086e70dbe1b8c39c876f0ec61afc37b870f014e0e2c1b48bbb04f609dc010827d08660b5c5e28bbd08ba1144817400182b602d402681f31f1e3f5480982b70682088400081f1203202fc763817320223b345bf86e3051a1d8c5f8870f0d653b1e1a082b702b602d40269021189a2e541468fe91d8e30ea810c0ed06820adc02681fd02b61b9c37187390ec61b3438781290a0e0e3a80cc34104420adc0ad87ac9f8b1174230903c83e307cc7c78fd520260d0408f862d0c420d341108001056e013416480c91cbe07c48088fc5192540461a08221000205cc1d190109f8b01dc15b86710ce63f1461d8369146e)) (q (ReplayFast.packedGroup 6 0x2ef434fc0ed067a0482348cf0b185a0acc1b4867d072e0e321c7c3e70c4219c4339862b02e205cc5de84e1189a07c6262867d153d000e05080011e163c0c0ad80b7016a01343388675000607c42ee85690ae6177c305847b071e0ab434f817102e61a4405386bb0ec61c7c35586fb19222f3479d84c519020fbc1d384328df708dc20685c88d5702840008f0b1e060ab40ad804d016e2f7c63a8c3318ee08dc75c850105023da463746918cea182c23d80011e16028405b86730d222f7c63a8c3318ee116c1b48c6f1ed23b2421682810542318c20c899e8d2319d430580011e160284339845f08b23fd461d8c9118fe0da42068ec9172a0a84348469f871e0ab405b8671016a07c42ee8675000215a43058573000602847858f0302b619cc5e88bf118062fe41b48237081a172422c8bfb1d920a845bf86918502267a2e4c04d0d210e3e0018bf5000640dc0f880010ae615a40508f0b1e06056c0268171177e08c462f8c5518ba1034262845f0d3e0fb20f8c003014200047858f03009a08c40f885c900023c2c118800301423c0c0ad804d0ce219cc37d8463014e0e3c35d8bd117e20e8c3b1836915162a1438f85ad0d55118e22e8462871f05cc0b8800300023c2c11885c90df60284781815b009a029c35e874f0e220e3c33e8ff518762f2c1b4833d07150e3e05080011e163c0c118815b009a029c35e874f0e2205c42e4838d071e2eec1b48bb2871f02840008f0b1e0608c40ad804d014e1af43a787110b920cf41c746fb814200047858f0302b60134602900902e205cc5e78c931d5e029c35e874f0e223c1c1c545c9809a028400080031e1608c41ca85c88d57118c05b804d0cfa1a9c0b98bfb1cce10cc5fc83a707620fac2008bf68d4f02dc026901288c73f14231846102e63caa2e5ce6718fd17267858f0303e340dc5fa8bdb18ba05c45df850102b6400c05386bb0ec61c7c79c405d898a3dca001c39b0006000405b8671016a17740be83a300ba07c4785823101423c0c0ad804d0cea19cc2e585c917d630fc8048e83150a0a841198ebb1d6610946458ec9190517363b18f288b9302840008f0b1e06056c02685c88b9702840008f0b1e06056c0268c610b9317241198eba8b9319c42e485cd15d507c605b8671016a17740008f0b05a20b3c0f88c61185e178c4ac827f18be08fc60641f1859e0b4400081f112a6082440441f1859e0b4405b8671016a17740008f0b02b6013433981f1151625142e38c3f04fe0a0460a8b99047e32542f38c8b1dba3b242128c8283e30b3c16880b70ce202d42ee80a100023c2c781815b009a402413085cb0bc6256435b8c3d047e1dbc60486a303f501760be8001016e19c405a80030bba0e8c78580a10ce601741cd8aef150e2b9c1308c3f17ae30bc33e813b070a30ec0bc8aa9177501760008f0b016e19c405a80030bba08c40be83a30142056c026839b1e0619c4339869d15de2a1c57385cf20123182001c0a100023c2c781815b016a02bc02686750bbe000c02e86070c0a08c40f8827d053e0a840d2823f1d92083c2b583390986029c34e86bb07321d8c5ed8ff905b5130e3928c7908b2320a16dcc5d02f22efa0f8c5df00023c2c0f8804d005608a403086a70ec61bec16c8f8904fe30ba0f8c0011e1602840ad81f102f20b6c5db8c0d17a630241b482ca85b7000405a80af0c5a18840d2823f068e083a0f8cc11047e2a0202ec0010ad2017478682db09860a0413e8675000215a430585730bbe02847858f0302b6013437e86ab18ee07c45cb84591d92320237ec2db09860a041548675000215a430585df02fa02847858f0302b6013435186a70ede1d8c35b86fb014e411c7c4845917121be67648c568d5702a402680671ed601842068c63004a3ec45c644c3800215cc2b480030bbe3c2c02e8c3b187a05e411b8231185e2eec7c484c31f310b6e33a80010ad2182c2b985df01423c2c781815b009a1bf41508ec905b630f46198c35046e11641188eb885b719d400085690c163c2c37e82a11d9215cc2ef80a11e06056c02682a90d560b6c1cc8bdf17c2116434e42db855219d400085690c163c2c37e82a11d9215cc2ef817d01423c0c0ad804d0ce60e8c355839906d21a7416d8a850df61be421287630ee2320463786a70dd208dc2068267000a019237ec0010ad219c42ef817d1e16028433983a304621aac1cc899d136a0e144c88209123608dc5f48e8318791aae00085730ad2013462f8c55046e103416c86fd00ce1ce43554e8387320da44ce400382fa000478580a1016e19d4001845508c6116c22f8eaf1f1a15a42b9860b18de31dc764842d1ed205541508c630502106446140038bbe02840008f0b1e06056c02682310466000a540c6190c5a06942cb8e8303d108c682a82ad185d07ce0538eb90d6e1dbc37b8f89185e09fc60641f19e1630f41548003814e1adc3b786f707360b72000c0a102b602dc05a804d0ce219cc0f881f302e2000c2ee85df046200045ea8bef1836309c7ba8077018e029c35b876f0dee409c1d18c1907323e2434e823704fa30a413b85f5182e14b41b48a80a04f07cc0b8800117de031c0508bd500ee08c40ad804d03e2309c7ba80a70d6e1dbc39480b70ce202d400185dd0bbe3d042fc8c2918461a5e20f8482800308c405a800303e605c40f880a1009a) (q (ReplayFast.packedGroup 6 0x2c05080011e163c0c0ad8bf9153a25625c6cf0b186615cc3534b8ba09a3c2c6178c330ae61c920c0c38102f2002c05080011e163c0c0ad804d014e1ae43b886cf0dd2256473385731716060409e800901da09ac7828bce83030e045c586b70ede1b4c0ad836903022fd25c5c6bb0ec61b2435b876f0da600047858c2f171a2fc24accbc3186631540768ff088c7118c60246c18ec61a52353cf8d08ba30fa1c6c7250d4d0e0600080030016172c78581f501423c0c0ad804d05b60da415980a70d6e1ae43b787710e521b3c37486c1027a0024133826b04fa0e3463a8c931cce0e021c6c0a100023c2c781815b009a029c35f87390ea21af43a787110016000c05480b50a023ab433e838d07260c142ef85d08b9702dc05a8713206231d481a85ca8e2719c42ee85730bf231d422a8c708d83002c0018001016e02d434bc6710bba15a42b985df0bf231dc34b8c7085b731540fdcc5d1cce40420fac72d1f19002e05080011e163c0c0ad804d0d821c4c0058beb17ae07ec15a80a680170b6c005817d03ea256216dc00b0e261b0405080011e163c0c0ad804d05b6029c353cc2f056a318216dc00b02b61adc3b786d305b6060481b42db85b602840bd42db8016047c16d81f5a02202840008f0b1e061c4c0ad804d00161b046308c2f056a029c05b84330d4e0ec4629400b8e261b0400180a100023c2c781815b015e013439280a70d721aec3b887630d9e1ba438f81f503f6002c0b88173171604f4786800901d603b41338b9b04fa3c1c7588bb705062dea5c5c17302e2000478580b7009a0da45c58c37177630ec61a8407098a10cc1d383e89e1b18ac31083e709c219c43398c3f177607c461d4f078c5a1884642c23b068e2ba20fdc7130d82028405b8eaf08661a9c1d88bdc80173e640fa80a100023c2c781871302b601343608725014e1ae43b886e90d9e1adc3b786a3000602a405a83691e0e04f4005800901da099c13e8f0d081a102c20381fb191232145e38c67060605e42ce852d1f6203ac5d64fb1896613e27ccc1f5014200047858f030e26056c02686c10e4a029c35b876f0e5230dc7b5c40708f93ce602280909e53101c0314b97809a048a34fc3b1086507d605080011e163c0c389815b009a1b0439280a70d761d8c36486b70ede1b4c34f8eaf172e1b0434f8eaf014200047858f030e26056c0268725014e1ae43b886e90d9e0da40fa826704fa3ca4798c00b027907d6360869f1d5e0da405080011e163c0c389815b009a1c9405386bd0e9e1c4435b876f0d460f9c00180a9016a02bc0ce800503ea08440fd840d00c907d678587250c5218841078575067218040fa838a9e531b0405080011e163c0c389815b009a1c9405386b70ede1a8c1f38003015202d431486211e1a10340fd8303182718042ba41fb809a084411d824303f6304a786c0a100023c2c781871302b6013436087251e8d3c1e02680a70d761d8c38f840107520faa76ec0ed02793ae627f8c7e9d6718ac282862107ce13843388673153e14042628bc49d5f000478580a117831e447d78bea972f30d45c58b96971b02840008f0b17ae056c0268b8c972f00047858bf101422f5c0ad804d0a0230ec5c6c17917763fa4165837b02fd2e2e0b9872d8a0230ea392c2b320911a7e38986c1014200047858f0302b602dc0268423085e10cc21a8ec90d3e30fc61882bb0d4e029a34fc3a70e261b0405080011e163c0c0ad804d0566029c34f86a718da2f745c5867d06d2009c3928f5302e22fda392c50507ce188433886730c5613848218bc08d4f1aec3b1871f074e0134815469f814200047858f030e26056c02682b3014e1aec3b1871f0d3e05cc353469f814200047858f030e26056c02682b3014e1adc3b787170d3e2fdc016840107911a7e1598713014200047858f03009a1a7c0bc8be718d61c945ca469f85661c4c05080011e163c0c026869f17822dec5d98725805a3d4a34fc0a100023c2c781871302b6013415980a70d761d8c36486b70ede1a8c34f8bdd005a100403147138d82000478580a102b6118422f8beb187e324c630817302f20da460282cb179d1b0600180011e1602840ad80b7016a19c42ee85f90d82117c2298c87186e2f8c0b9817917fa1cb462c46c1800602dc33880b50bba17e42ef80010ad202847858f0302b6013439287131912101c360847e8e5f12fc07681228e5b0da41658bc68e27013405b815b00023c2c0508f03016a19c4392840d0d82000c2ee85f90bbe120c61b82b304721722360c72d0e5e1d8c389871f0d820fac05383a7075a0acc540c43318691c9600085690e4a317a4acd03718b9254e1f589458e361dbc39484828e4b103400180b70ce202d42ee85f90bbe013405b8c5909061cb43b1871f07d61bf61d383ad1f710e3e02686fc8007000c1c78c408dfb13140918e5707d90e3e0008f0b000630b40508bd9016e02d433886750ce60da41c78f3118a217742b485730c16313c622840d08be11646268c4702e63b24355c15511c10e3e00180a117b20e3c6228e6709fe311a348c2b306d20034213826a871f02840008f0b1e06000c61682b302b6013405386bb0ec61c7c05b838f189e10341f583a7075a401a1c7c6bd0e9e1c4435d87630d9202840018bd900023c2c616836902b601342b48c51071e2fcc3488c4d02f2) (ReplayFast.packedGroup 6 0x10040324a958ce619c454a4f05800219cc05e80c9017e032c2e5827b003202ec2328c49051a2e4277ec6290c4215fa09dc33b1841000e03b8001009a04ec27e8eb91cce11c4642843318ea30ec1d383b118d600b42008003190e3b245ca80bf1dc20a9c16082c7189a309c14081a3043a099c0328f7b0dd53b862388433003619c434ac6950bb9000e03b804d0196114c71582a705820b1c6268c2718ba08740b280029c57114c06586710bba177c23f8e2b1d8d3b7606484590df53ae627e8eb89d67114402683ad1d653b1e0268eb3880e0faa050c04d0ce63c2c13d8c27034e0adc0508c109d5f032405f8b868007000c0534a9f83462a5e10e904e9503101c2008c668f2b000423586710bba17e426085f50ce6311c5408c81046e02ec02c805b1f3e1e52260c67304f600642604a81988e30d433a867301c603645fd83a30df32e3c150869785023a0a34acec7085d130633a867304ee09ec05d81a71d5d0e3e1f484bf026104ee09c813b071e02c434b438f98ba19cc1b486951876006413d413b827201dc02684c1027611ec1c782a705820b1437c8c2f2006310405f8027050223f6800807e871f04ec23580010ce2177447e8265885e10cc2478263803602ea09dc4c100ee19d447e8471085e10cc1d8844d00fa04ec15386f9152e0b6a09dc67511fa11c421784330762113400d8c8509821404131813b0272000405d8087071e099416d438f9f1a30dc5dd845f080e0e3a47ed0110983140433983690982006400d80b1016609ec54042638272015c131869798ba1a5603b80010ce219d4339836918763c2c1628277190a09ec6138c7f033a069c15b8c11042e1a54643846b1d651a5602680cb08a2413a131c05709820b6c02b84c10a0204ec09c8077009a117c34b88fd08f611ac37c8c57017e009c21983a701021ac435787630ee21a5435c800f04c6029a47ec50100ae130434b867518ae11c421784330762113403e88fd054e2a7c37c48fd8cea140462b8471085e10cc1d8844d00ae000405d808704cb31642038a9f04ca23f2763c48f01751a5e62b8c85185d1306280813900ee000433886750ce60da426081f51e160b1413b827b033a069c6428c6f0d2e119c759c5dd017617e4757c0d90549321633982c504f6008423884328d2f013463d8c21181e032c22a82b7204113061b4813900ee000402683e708be130434b847b01c611ac63b85cb017e009c05d8081054e400234bc45f0a0201dc0008675070211c4217843300420ec4226869701aa2a7c05d82c5186d0e060268673186a31ec78582c501960e02260c45f07ce01dc0268671098211ec2358c7717e2172c06380271ea60a9c15682cb0bb931de23586290c4219c478582c50bba17d42bd44c188be140403b80010cea19cc2608471085e10cc01083b1089a01f434b8a9f0b962e36162827a953f01dc54bc0cb080e3b8234bc673054e0ab405d827b01ae30b2260c04d0ce62fec61a8c7b018e3c2c162838184f6101c61081a7056e303c050c0a7042e00ac001c6bb1ef60192000c671016a02dc0508003019202fc065800117b22df45f18ec91df23aba04ec4bf0245002e33885dd0ae631142fc8c708003000c05f80cb016e02747b4800b02e605c406480011e1602d431086710ce618ac16d81f50d2e0da41c08391152e31fc33e8b8d09b631f42608a9e971b02740058173016a02dc0008003019202fc065838107220b6c7b48a9718fe19f45c78c7b188e3c2c0fa8369015219c43398527152a125424c843f0c02319420c8c80952f02740058173016a02dc0008003019202fc065838107223c2c0fa82db07570da433985ad109d0e0633885dd0ae60eac6384181992613145e7409d870218ac00581730c4205c41f384e10006032c05f80c900023c2c2e586970df20da454b81810a0202746264a9792b207c4546cb951d92321a0f8c6710ce607c24accb991d92322a0c0cc8318fe19f4759409d80023c2c00180bf0196002c0b985cb0df20da40b8869701da0e0404e80a11e0602d41d6850119262e542d68181182208ec7ac81891fa51be662e8c591712140437c469788c62dec7648bc68b9730ec5c28c370a023b2461a438180023c2c00180c9019602dc33880b50bba0b2c0058173017e0eac62c836907010eae2fc8b87189a3b248174381801605c400180b70ce202d42ee8fd5000215a431581730c420f9c27080cb0ce6321c64484c5081a2a32165cc2d0bf230da005c003018e02fc5bf80cb17fa3b245fd80011e162fc40058c050b5a19cc5fa82cb06d20eac5fb843f152d0b2e00180c7017e2dfc0658bfd1d922fec0008f0b17e2002c60285ad01922fcc04e80a11e0602bc316862117ea3b1c1b48c0102f22ed40768181190a2fb20c0c04d005606847e3826a8017000c06380b7016a19c477e85dc80070004050800b00062f7c73385731d5d000e0058003014200047858f0302b601340c0817102e60b6c5c581f50b960da405386b90d7a1dc43a786cf0e220b2c1c08e671dba118e7c78bca8723324c2808eac87033c2c0fa836918f231d45e1867d067a0e42165c0a100023c2c78180b5016e002c0c08b8b02b6013400181730b96029c35b876f0e521a5a0c0c00b0002056c1c08179171606045c689591cce15cc7a78369153a0b2c2314a9d979e11745e2495982f2))))) (q (q (q (ReplayFast.packedGroup 6 0x173c10e8c830452311a214c00d05b20da4212842880170b1c00582c90eb11e56338867318e231147128bf907460e6454247598ce219d42ee848b18e2159c30542298c52188433882c10bba1b1411445c98ce20004227851d06d2059402683e708b2114c26186a718f638943ca8bfb05820b1c6238c21043a0e647be806685b300341598165000601dc000804d0ce2029c35d87630d92172427f8c6f1e6611cc16c8bc48e5f3d745e346fb809a413c10e8225205102860b280770141198e239847718f1172600682b300ee059402680a70d761d8c38f86b90ee20da400180010ce213fc331851f0a3a12fc35385c907d11a9e205840718fa148463d45c98d9e1722331c00d056613fc1b4800308d2198c63d447f8bca11fa331c07702ca013405386bb0ec61c7c35c87710d9e3b1c2e4c0771e6110b62b4860a87030cec75f42cb85821774114c5f70af5070e2348477191500360b2800300ee19cc00684231cce11bc2198021076208a41658f0b190a09ec13c82bd04fa0e047568c1f188a318c22b821d005a3da479081c28703399c230845318da2564783802d1fd6020a165c46f08660ec43388001084604dc7c68c3108c2114c2008c3f186e3b247708e2502aa0b045f883a3185a0e6447642298ce20004237851f097e10cc1d883a700360084733804d0ce60b2c7858c8504f61eec15e80a70d6e1aec3b787630d461c7c783837d0452307a1bec04d07dd0b2e000846f08660ec41d38423009a3e34618842d08021c6c38f876f0ec61ca435d847d014e30dc1538ee10e4900360b28003000219c41658381001a1184261845708ba1a9c02d8f3318f63c2c54e8e251eee0d045fd8663188e0af4362400d87020aec0b2800300ee00040268671014e1aec3b1871f0d9200347858c3506fa30cc799847305b22eea1becf0b075a0df4216c001009a19c428f851d097e0fa420584070b910df678584691d6630da006c381057601dc0b2804d014e1aec3b186c900060004338842d06fa003436d84ff18de3ccc23986fb17891b6e000804d0ce2307c799847317720b66397851e84531aec3b186e30d6e1dbc37b82bb000201343398c45043a070c13e8279003a06740fb8339068204bc5e141c3857619c416b82d9073217945fc8e2518e1003615d807702ca013405386bb0ec61b8c38f80010ce6070c6108c47043a07e40fe819d001a0ce41a0827b07de2f1405884bf0269070e03b804d014e1aec3b1871f000219c41d687b11832070c05c851f0a3a12fc1f4840b080e30942908c2283871ae43b886930d6e1dbc36d86a300ee0134339827704f609f4009801d033a069c603802b0452003c0e1806501d60ca42058401174230943ac8c1c8f630eb402680a70d761d8c38f80010ce219cc75983ef097e147c05c846904f631240ce8a9686fb19cc15e8ff3051a09dc13d827d033a0df2362c67108e6147c28e80bb099a0394070852e86fb01dc02680a70d6e1dbc356837d00561ec4026902086fb1adc3b786ad00ee0df45c0442d857601dc0b2804d014e1aec3b1871f000219c461a8c17085a30cc79984730df62eea216c001009a19c41d683ef1d6612fc61b84690a3d0e0600182cb000218b43108671187e320c7858c2b0702130c22884251e66322c1a68bcf1c4a1b140768341155230121c0cc3f1e1630ac3dd816500ee00040268671014e1adc35d876f0ec61a8c38f838118a208742168c791e6611cc5e786fb8a3e03b41a084bf1ee510b60008671075a10b42058407191e322c23485210a3910b6000804d0ce219cc1f48065097e009c015851f1732305405c8f4487031aec3b186e3187e3c2c61587bb0002013433987bf057a085c0cf827b03ee006400e8339068204bc5e742cb82ca01dc026867108ee10b478582c70ae617746198c6b0bbe15a41c08c3d0e361c7c206876f0ec61ca435d8483014e0ab4165442d800211dc0b2842d152a1bec6358f330982305c6168bbb1d73087463bc3410f5931ae6358c6f1866114463b8c7098d70f9c22c8453186a31dc63d4a95855a0adc60c46fb800210b40b28077009a029c35d87630e3e1b8c1c086fb151b19c423b851f097e059403b8f330982305c0508bba898319c433a82c50bba159c260860a8df701343398c1f18663114162827b043a06740fc43818ce2000423b851f097e013479e83808b9330dc2908c3887030f9c61a8c77070110b633884770a3e14743148621058217742fc85f70af6016c266852f01c202ea050c0ed06823dca001c00309fa3ae40508c5d0b9201dc0b283690859172605f80cb151910b664982b5085a399c63a84611dfa2a54626804d014e1aec3b1871f0d721dc437485c907d61bec1088229001a0ea46488c1104ce31ac0d28553009609f40f54a959cce10b46498c7508c20ad402680a70d6e1dbc35d87630e3e3bf435c87710dd21ca400082bf1e1a321c76382b5001a09ac54a85c708fd028600184fd19263ae47338c7508c201dc61d8f0b184e0ae47828c5d02ca0282782c4fd18763ae40648f05057a3132050cf0b184e10b47338c750142172410e8c4c885b399c63a8401080e31ac2168c868143399c63a8001057a02847868407190d0a3615e828c9f3302b4183426588ca09927c7c3b11ef7035c2264f0d88ca0394131c26308653c1e0268c2b18f23144636821d005a) (ReplayFast.packedGroup 6 0x11dc2358c868dfb101c000804d0ce2147c25f86fc8e5705940b38c5c80cf1dbc35180668e473c44053471985623afa214c67105823be21f7c2bd01750f2622a84511e550bd619d81fe855f088402680a70d6e1dbc3518065000a413a09cc67304ee0bd405d400b81c20662003c0450125000e001800b000e031c06587b0800f000c00581390ce2000428f82af000e12fc62a87b11e6605745df80ed1e3a2e5a157c00b000e0abc59e8c6108ae2e2c1e442af80160abc63084570f760f2600380030ce2000409c851f097e002c03b804d18aa3ccc5df80ed02c60df60538f1302450abe23d80070272000c3388675055e0df415385dd0c1616042b390290556307a1bec003001604e4157800718aa0df4733845118ad0df600380030ce2000409c851f001601dc0268c1b18aa310410e8f33099a2efc62d8163083a3bea157c00100be0b0402d86c4800f000c33880010272147c25f851d001601dc02683c907de0df42148c6108c2310439587b1055e102c0ae80a70d6e1aec3b787630d461c7c031800707d110a600186710002002c03b8675058e177421485690c163e9477089451882415462f8edd18ad0df61f783c90272002c0018077009a1c8c630846106fa1c64460472387de000c338800102721474005879502720f9c1e483ef0f7e1c8c22c80030ce2002c09b867511da0b1462c8c4118ae30bc7648e2517120a840aa8281118523b61f386290c4219c42ee857b0bea31623dfc6290c4219c415385dd0af617d461182ab18911c8e1f780030ce2000409c851d00161c8c3cac40b0e5731642908c5a8e470fbc1e480030ce2000409c851f097e01dc0268723014e1adc35d876f0ec61a8c38f83e9074e001c1d6843300ca311c10e8c208e47002c3df800287df0f240018671000204e428f84bf00160134229840707de1bf46308c410bca1caa37ec2c711c10fbe1e480030ce2000409c851f097e002c1f790188bf30f9c16c43ef880e114c02688e1054e0b146178c1b1882068c10e81f90dfa0fa20fcc7230e721b9c0fc43c987ce000c33880010272147c0058077009a0f2437688ed0f2a17e463084c308520ad44a280a707de315a4a2c15d17e90fbe1d684bf009a1aec3b1871f07dd17e615f86710bba17e462c48ed8792000409c86ed0016315c0268139000619c4000851f097e101c22983ad1c59238622986710bba177c39548c18e3e1d8c35d80a70f7f05743d8cbf50f2b19c47128c5886fb118433880010a3e12fc28e804d06fa0e9c1d684330d4e0fb21bec4610ce2000428f84bf06f91cae4a283ec87930f9c09c83c885b318a42bf41398016000c2398c550016000c2348c590016000c2378c570272002c001847718c20b64203872a8273000c237800b18ae113c03b800b000611dc63082d9056a013409c8759814e1aec3b1871f1d651cae33985ad151d1c6615782b918310b6600582d908533c2c61742d9800611dc2398efc801b009c04086af0ee21cac7b5400b8006000431686210ce219cc00580bd018e032405f80cb07020b641b4800d08521b6c7b487191c4a2fec5fc8bef00b63ccc114834d176a30141a085ad14651c6621485050c5a18843398c7118f63d743978c2300b60d341a08229146616b4645442988d211cc638400d8006002c06380cb01920e0405e8001001a10a436dc059057e02ea006c00308de0032214c3e7079318a4310805f0afd0e063388bf31c4a312216cc671059638945f8828d16fd0b2e5c8828d186d017e31486210ce20b2a006c00b019602fc06480030ce611a423b81c318f631245c8828d186e0da42d69019151e03240658c490ce6017c206894b04863222005c003000219c433a8673001a096c1b482d90846399c237842f0a3a10a41c083c90dda31142e48f6900161e5403e82811d5a173c15089a48b9319c433a847b08ae3ab4216c2c708590f26001846f08660ec47338c630ce200041d3801b04b604dc33a8673183e11f41148c4507923da4638807d05023894150815511810f2610e802d009a104c03286a50ee21c641e4447d9cce3bf21c0c429000619c400082d908de00341b482b30cea1184229847d07020b1c3768ee1085b10b42ee438188de10cc1d8801b0ce2000428e842f06d2096c33a867304520e047648e250a42122c15083a30b921aac548899f05a229ea355c40b080231a22e4c13702aa19cc621840111c10e06159804d18463124633821d005a100403286a30ede1b7c1c0447d800611bc21983b10ce200042178077026e19cc6368ee51916100471286aa8853000c338800105b211bc28e851f097e10cc1d883a71cce0034159816500ee013405386b70d761dbc3b186ad0e521c7c364842918c600b42e486db0dda311423e8f690502020a23ec41308f91bb621983b1003610bc33a82bf1e1a3dec05d45c985b2000c23784330762399c33880010a3a0e9c28f84bf001a0acc03b8165009a029c35b876f0e521aec3b1871f08521ab40508bc3099e3e2c639841d08f910a60268f6b07d2102c2008c690a42319a16cc00d06d2059400180770002013433882d9089e147c25f85c9085231bc02d8f33178a03b409186c70d961dbc3a786d30dda1d642b98c8308ae31ec7128bfb030a0e6462382bf0d891d665e2844f0566000431686210ce219cc610834d03460d041358a370f5a)) (q (ReplayFast.packedGroup 6 0x3c46024125800611dc547846b16a611d42278bd917c22f8c5ef82ad0eb100ae001879100020134339822900562f6c1898c6102923edc00f812500f20ad42d68c571cce10cc62a844f08ca11bc5a98c5918ba101c0b58aaa824b00ac54882bd185d00ae11480010cea00ac0928f0b057e0b2c2e885cd08f610bc2198f8f0db504960158003000219cc23c81251cce10cc5ef801f0291049623c82290f7600ac00187910002013433886730ea23b040a482cb01ce0af42fc851f097e1efc55485ad18422f140d1834120360492554cec1186a2eec0b487b08f7f01345e78c3f185605a41a081a32036301a2fcc2bd0ce600040a480e71d82000c0268a8f0bf21ec47c68c21178a068c1a0901c8f6319cc000814901ce3b040018791009a01ec22e85ad182e2eec1a081210d961d3c35e80a7018e02fc5f88ef1170917e60018a8f0ce600040a480e71d82013461f8c93180e01e481886cb0e9e1af42fc80a68ea3000c000804d17be2fac5ea8be10b9a016c03d845d1fe60a3415e86c517a62df4547819f042e02fc82746ed8ce219cc4168879070a210a2fcc0c7017e1bf2165c673059517360018bc08057000c3c88001017200ac2e68f0b0dda1ec43df85ad0bf231bc2338c7a8ddb02e405982291e16174476086730002052400e862d0c5218845d045d180061e440008be317d63c347d745cd800600ac0e18a8f017208a43c880010ce61eec23c87b10b9a3b040a4801d01ce09ec3df85ad0ba217e67338f0d18e1174660a8b5308ce31ba2e6cbe308ce2f7a0e1c0b900061e44000867308d2070c2378be318f605242d6801d04f630da23cc621045217e2015c44f016608a40018001009a18a4310867301961bb45548a8f183a3c2c392802b1d82052400e80e701e211e42118e671f1a2f0c2ba80790486029c75586bb0672173223ccf0b0e4a000c54780cb08f6113c3c8804d08f215ac58a8079014e1adc35f876f0e721a8c3a88c250b5a3cac640867d0bc21742612c0cb009a2ec464a8029083e018a58ac67508f6180c3388c3f187630f433e85e1083e2c5260ec0030dda2aa454782290f763072554c0b90166000c3c880010cc61b142378aa90b5a31ba60ec0cb089e02e4000804d0ce600ac7608149003a039c13d8c150846399c7c68c1f178601e41a08f0e982b113c0018791009a2a5c03c80a70d761d8c3648c070b5a30845c08bc4980f01345e78b8118552a5e22780b9009a2a5c60b8bbb00f60d040538f131f0900ae065844f0172000c3c8804d0ce62f7c5f58e671f5e2f847f9828d04ee01ec5e98b7d04fa029c0158f510105301620380cb089e02e40268759152e2eac03c802915551bb6316862104521bb47609019016619cc0008149003a18a45d0c3e70aea090c5ccc3471d552e5e0b48bcf178a2e2e2d68bba97030d0409046fd980a3bc45cc46ed8196113c0018791009a2fac15d90191e163c0c7d7846f151e029c35b876f0e523daa157c2b7182d08a62148b530582000c000867304522f6c62c8ed70292005c07882af00060c4c5ed8fb70f220134227847108ee11d462b8c5d17023152114c42916a60b0400180010ce61bb41148be305973b5c0a4801701e20abe5cb80ba845310a45a986ed0006000433986fd045215cc5ef8ed702921b6c0788b96845310a45a986ed00be399c02d86fd0ce20b042ee85f705960acc03c8003000201341148a8f0792029c35b876f0e522e2c6108c81083e0aba5c5c5df08522d4c72046fd8ce20b042148b530dda17742ef82cb056601e4001804d07ce114c203805f0dfa2a3c7fe4b538006000406380bf01962ff45c88ef117c51bb60018477151e11d4238844f01660b2c1598079085200040268673014e1adc35d876f0ec61a8c36486ed17422e2c5f187951d8205245a98bc69743000c000804d0ce62f7c76081491786007407380f1175200a4030812104220ce47554b8b8006000402686730eb22f8463f8ec102922f145a9c0e7153b131409146ed859601e4159800308ee2a3c227804d014e1ae43b8869308ea11c42148a9d0dda2d4c63d4a9d80f2000c3c88001009a19cc5ef8c1f18de05240d1842701ce03c4007802917511bb60018477151e11c422780010ce61d645f08c7f18423b040a48bc501ce01761a0805c859710a41608003000219cc1658a9d1e1630dc5eb86ed1dae05240788b8b0db62e5e06b80e102b12e2e0018bd71d822eec3398001029203c45d180290f220134238847708ea2a5c61d8aa91703109c20384c500c60fa477186a2885311ac2144a91800600043398bdb152230ba54ec2cb0582000c0008671153a017c2ee805b07ce159c09c8f8d186e305c61e807b08a20adc20f86c5151e0aba54ec2cb0582000c238847708ea2a745548a97151e0adc5a942cb817e032c1654b5380f6113c001804d014e1aec3b1871f0eb22f8c3ca8ec11e762f1a554c003000219cc5ef8a9118652a7600180010ce62f545488c16952f000c000867317c230d4548cf3702912a3e0b4816d17963b045f3499f986a3fcc6074759809a01ec3ac4959988e116c626494b889e32142608c6a928b130461748eda09e09f45a948c383461bea216c6710cea10b2460cc4d098a2ef2376c44f08a6115c2288ead0ae61bb463747b18f62322c2338c788f7f30dc2338c328f6311ac23a8c708f2b) (ReplayFast.packedGroup 6 0x3b040018791017a1c94006804d0ce2018c7568c6f178a2eac61a802900f20274053844f0b9240c42e78c7b18fe38941d18fc5073221a204ec059009a1adc35d876f0ec61a8c36480610246048410884bf06720272031c067000a3c2c2e686730002052407880e7003e007401584791d82000c3c880bd0e4a0034026807b0146000c3c88f0b044a016402686b70d761dbc3b186a30d92018c2d68c3317463e14014833900c2048c10884bf013b083c05c83f880c71adc3b786a3009a2ec463c802900c208dc2b58c94800b0034033802b0006000433886750f76018c760800502d205845478bbd179e2ed47128ef10c0e2f1c22485e5110500160158067001a1eec03184791d8200143498f2e800b019c3dd802b001a018c0018791013a10944f8827d00f619cc000814901ce11e4760804d014e1adc35d876f0ec61ab435186c9013e0014811807f170601841488f92800b01ec02680a70d761d8c37186b70ede1ab413e821d209e07f4002819f0682020c5db829116f5027e0268bbd1702306204ec673000205240738ec10f621efa031c00300022fac2e68bd917c22f7c5ea807b08ba018c0b48a8f1e662eca031c21d0192000c02680a70d6e1dbc351806317660d043914063843a0324001806301de3d8c5ce406380b6000c026825f00c22f4c012802d034e008c1d78bdc801b019c01580030f22027c78585cd1d8211e405e8b970b9a19cc000814901e21c941f384c3009a19c4092800d186a2eac03c8029014e1adc3b786a300c6101c35381c30a39003633980010292039c760872500061e44026867100f6089405386bb0ec61b24006809d0a3d0036392804d00f6029c35b876f0da61a8c00187910ce600040a480f108d2070c15a800d0b5a1bf41cc817e824b173433980010292039c76083e70986000c3c8804d024a01ec05386bb0ec61b2411282290b5a06040914229809a2a7461d422597162f3a092c04d186a2f1463f8079098a0df205ecc47185a16b4628409fa032019e0158003000219cc0928067013e016421682c70ae62f7c76b8149017603c4114409f80ce04940158003000219c433980bd1d823b5c0a48479002e03c43a882c5044a027c0b4816d02c22a3c2fc8bbd17362eec5da851f099a00a47788e2517922dec3978281083a3fb2112c02b024a019c05e8ec100023b5c23c86730292005c0788751058a039c54a804d0ce2130428f84bf044a305c5dc8c2100f2048c365874f0d7a1d640534225824a19c400084c10a3e12fc0158067017a3b0476b84790ce6052400b80f10ea20b140738a95009a089410e86ed1e7e01e40d186e70df61ce43668759178a0d040944759800610943c8422580563bdc5de9029044a1eb2260c02b024a019c05e8ec100023b5c23c86730292005c0788751058a2a5402684c11832305c60f9023184e01e47ba8567014e30a435b82371da91306015812500ce02f476080011dae11e43398149002e03c43a882c5152a130410e86ed0eb231dc5e24759834601e402686fb1e7e116c3738bcb0e720d0479244c18056311c03d84c08ea32a5400086710cea177405d82290c1616042b39029183e17e475c8bc28ddb31dc5dd44c1985a256446140bd952a000c000867117b22f845ef8bd50192087405e851f09aa2ecc0b48c76817b000c0008bdf09822f5c0d1807b17b203245478be71e4e1bea033c1250056000433980671dae052400b80f1017a10b416380bb0453038c06c8158817b04941f380671d8217e401584790c5a188454a834d017a0b141148c470d27308475c8bc48bf3000c00086210ce218ac0b48161151e2ed428f851d0ba3148c26e44798002031c0648f351d5d08a61d6845900f62a5433980010292039c760804d014e1adc35c86bb0ede1dc43b186a30d261b24371822908f22ee47b8812288f319cc000814901e2039c760804d0346003c0148ba5173608741a08ebe845319cc000814901e230b45d18f63182d02f63398001029203c400f8011002e007476083e70c52188433885dd1f3e02ec13d857b0b2e02f42fa82290a3e14744f183e115021bb2114ca9507ce000c310862b151e13841148c4718422f1463f821d098a0d0449e4229809a01ec22c8759186e308c54f8c4880cf049401580030ce22f645f082ad00f6019c216856917d23b740b08a8f1c4a2f42033c3ad08b200ac0018bd90192000431686210ce22f5410e82290a3e14740338be5099e14842918bb3069a2f8c1d18bd10682101c1cc8a3880cf19c4000851f097e013420583e900ce1c6a114c00317aa087411482c517ae068c22c807b055a03240268a8f209d08a61d683e7000618a431086710bba15ec2fa8be3080e38aa092c02b000600040268673016602e4227846b08ee11d45a98a8f024a3b040a4801d01ce03c413d8231045231146378bc3175201ec01480a70d6e1aec3b787630d461b247b180610242307c165c2110672083a114c02b0ce602e400081250292007413d823101e2000c23b8a8f08d608a42b482ca846341541188c2c859730146448c3718f6312403c8edc856b2d4c0268ba3186e00a479442298ce602e4000802b024a052400e827b01e2039c760800308ee2a3c2358b53089e013454a8a9700f2029c35b876f0d4608a45a98c23175a3d8c624422980562a540018477151e19cc00081250292))) (q (q (ReplayFast.packedGroup 6 0x31d46088b95075a00c40628083001e1b043584129803a00643168621068a04ba051c00116c62dc45b08b57056e00c406288fc801b18a4310800d00ba2f040b281630e56028c5df405d82522f6c0b48a8f00ba2eca094c16502c61cac5df805d9e66000a006c0671e0600043168621001a0d3402e8bc1046e0ad41658b6918ae306c6308bbf01ba16b419f80ed00a200045b483e700b619c416d88d908e6147c7a484bf02521b2c3a786e51d7e0e46108806c859718b4310834d00ce19c43398369059630845e28c8300a2068c0768341146e19f463f81ff08e6147c37384bf071f1ce43668128859718b4310834d07ce0b2c1c3c33b05210df628084630682309a165c3690ce219cc3d28a330a0208942d680ed1926198c28f84bf02521b243b186d102790ad602e8efc855f234c1c188de85230cf45dc425f849a01b211bc05d1782003403380010ce22d946178c35182e2eec61f805501ba0144076834108ba3bf41f381f508e6147c25f80a102521b2c3a786e5046e38945f880c1170a00e40368e31042230240cf81f6846f00045b280dd00aa18a43108c37018a2e140c0c039013701b4126857680bb0004160805d17c22d7402a80dd0136000c031c4fb17cd0176160800d00c6017402d84750d8a0b040c0405d8c5a18841a680671e06000c0e1805d0453315c10ec50118b9017631586210006138402f84290ce60da402e8463043a30846378c7f06821314517421d8cea19cc2318501184e0d045168125089101762278f4308c608740768c2118de31fc064805c843b113c2808463184e30043ca80ed0682033c78741c3800238a2031c2c100022d9461a805501ba018c04dc4750175018e001872c801b00340318bc11dfa3ccc1f382db1e660f9c5e0809b075613f4795409b9e660f9c1c8406380ae0b0403180e10176018c02b80010c5a18a4310847503862d741a2812f0022026c74f41c388ea11dc031800d00ce18b431086730386140462e8c2706d20d1419d882883873d0c0708057000218b43108b6f18ae30840fe81c3068a04ec387812f0ec600443718e9f04223afa0fecf4d1c8d070e1c9813b0d65049601c8e3e80c710a4160805700ce00040928b5d17c62f4406e80cf00c602ea092c1250386017a0f8c223019e413a0e1cf330582015c0c0c0011c52037405d41258852019c23b80630192140460080cf0f29032663d80cf17f5029662c80cf17e9027e0008b5f019e2dc2006cbd7001a18a4310809f01473ccc2bf409f8e5a30d204ec4bf1e7900360008b6501ba015c16080bb08ee003204dc24d0af5019e03382b30562306a033c2af185d018e23b8f03001a0e8403180671f922f6a033c44f08ea3d0c05386bb0ec61b8c23b80670422026c79f8c1a813704ec280833b184d019e22784751e86029c35c87710dd21adc3b7872908ee02b421482c1060e0bfc2ef85f704fa019c1b48c5918aa317c202848280c7113c23a8f43014e1aec3b186e300c63e1c5ea4063889e11d47a180a70d761d8c37186b90ee21ba423b809b04223afc031409b88ea3d0c23b80ad05820bfc13e806706d23e1c60d406784ce068c031cc2100571404613400d986a1cb45eb400588ee10b2001c47700bd00060018001009a19cc015800517b631041898ec1029211e400e801f01ce003462b8e670866315405c844f08e211942378a9104f60e346308c5d00f205ac09280a6801b000c002831317b619cc000814901ce005c00e802b08f23edc3c8867100f6003460d8f0b185e08c42d68c61058e0194031816b02be31745fa84771c4a10b2031c04d00c6029a032c4591679018e02686b70d761dbc3b186a30d9201841658120801b01ec001800506262f6c3398001029203c45d3802b08f23edc6208f630d4a1dc4357800d02be2fd477880811711003601580051882000c1898bdb0ce600040a480f1174e11e47b186a30ede1b1c35b82ab00f6039c0268671014e048c227845b097e147c62e40058056000c000804d0ce20014733800d00b23c2c118806300ca026c0528161151e11bc28f851d086617e425f83a707623b042678bd917be2fac5e886ab0a4a0fa45f1871b09be028a032ce670846000c000804d0ce601947568f2f17be3e34064814900f2007c219844f08ca029c63886b70bca1dbc394848080cb399c000804d0c4219cc315806700ca3b5c0a48479003e039c07884330862113c232846f09c2027404f8125014e01e403a8bbb18762e147788386824b013435b86bb0ede1d8c39486c901462f1c54e8c868147101c23f409f809a30fc5d88c8b00f200a45aa409d80061e443388c4d177a23045d28c2d18a2312433e81f1005201e420382611fda273c0478b8680cb000c000804d0ce22f645d98f0317d6032423080a70d6e1aec3b787630e521c7c0328433074e0ec45ee840107d212fc262851f17cd019e0018001009a3b045ec8f0317d6032423080a70d6e1aec3b787630e521c7c0328433003e0e9c1d88bdd08020e3a032c00317d611845ec80c908ca3dac5f1406380b219c423882c70d2a10b2006c02b000a2a5423e8e67000600040268471190a10cc00f83b11d362f745ec8bdf17aa2f5c01684010192087403286a30ede1b7c79f400580061e4403380051e1617347608b9700ce001478585cd0ce600040a480f101ce007c00e802b08f2) (ReplayFast.packedGroup 6 0xda40d18291056a2dfc14080c31346099c2128f7e856b0ad43398e831eca00f471142b5800219cc5af869716ad0a461b4867317e60e5c46f421982ca01dc6168b8517e2030c1cc818311ea1b6421289b080bf014400183a3152a059403b867300ba017c1b480eb0a0230041cc80cd150a109405386bd0e9e1c4415a405f80fa11ec2e5405d8cea19cc150872d01d61404600869717290036001800d00ba305c1b4805f024a306460b86750ce60a84224829117050176001800d00be01740928218856b0cec359425f88a23dba10cc4770ce2147c25f851d0a4614140288a950cea19cc150844904be0da410c8c4917220a4614089a0843301440b2807708a20a445c38b9301a2029c05086bb16f61d8c10c8f5a85230da406d80550ce6268414082831f42302a12fc4770ce2147c25f8a9502ca01dc6168b85186e30e40618451014e2a3435d8c330ec608661d68403201d01760288a9502ca05ec396836903461404643845100ee313406880a70d721dc436786e904ce09f4758805d175d05ee33a82a108921cb41b4817b030107ee2808c86830314045ca417b8ce6268414080eb8a02313202fc003001a01547ab805e8137026c6248bfd190e0334812409b88a2029c06880cf17e5017e00183a30c5a188433886750892055402f84770a3a147c29784cf069a04a202fc17b0a5a30b45f883991579003654a816500ee00045b18b7116ca2d9c02880d108a20da40d180a70d721af43b8874f0d9e1ba4388826704fa0a045ab800d1d622d6402ec0eb027900360b280010ce22d7c0e1839908ee147428f86b30a5e0d042678b5a800700043398003016a056c0068bdb17c22d745ea807b00a20adc02e8bc117d63fcc146827704f611745e98b7d04fa004c01888fd018a03045f18e4917a101765ea82b700a22f8403d815b016a0b24339842920762f8c228805d1fe60a3413d8bd316fa067410c818080bb2f842148be308a20b2481d8bd500022d740ad80a9015e01740628ecb16f9017615b805104464052006c003016a000431486210ce600345b4805d00be026c6174181818a413a02fc00d00ba31840018c1b18ae00045b4805f07ce02a4057862d0c5218842d681fb069a2efc16d81730302055419f88d8846f19d42248155120507ee0bc81fa80bb00340008b69000602dc05480b5015e19c433985dd00ba09dc13d82ef03eb004c036405d80ce00340018f4118be10a462c8c1b18ae00045b480a9015e01747658b8880bb1144539805100ee056c0628223209d003600180b5000218b431486210ce600343dd84ff16de308402e834d178a0d040fa8c350137026c13d41f598420144641807702b618a431086710ce60da40d18a37146619f42e785c718fe28d40ff81730aee1b9c30087390192262a02ec00d09fe320c001817102f23f6c63f867d03ea0da461a828d02aa04ec1d0805c83eb19c4339813b146d04e62d69016813704e42bb400d80be01dc001815b016e02d431686210ce210a47a085dd0bbe00346108c8100a20adc04d834d178a03b41a0901f0ce630d44cf827704320bcc17789431269028e1a080ed056e0144338867306d2068c51b81ff0a0e0e3c373409b98f60f9c0ad80b7015e05c40bc80c90792029c35b876f0e52120c208841b18ca31f41d784d107f1003600180b70ce202d42ee8f41085218b431086750ce600341a680a31fe60a3413b844905e60bbc0fa817302aa01741488341179a2edc04d821906f622ea0fac5011e8210a403b815b1822118c5ca837d207e309c6438c910432013c15b80c50e45028e3168621001a0d34001842900ee056c03380a302e604a40f8836903ea2ee46118bef009e03b422880cf014e1ae43b886cf027907d60b9833b03460144214815b015202bc33a8673010628cc0ff8445084a1b9c02287390d7e029c035809e83e305cc03b815b015202bc0008b65186e2fc460b8bbb00721144067805106820e4439141298cea11240aa812902f70da404d4129982e2eec1a088d6814718b4310800d069a10a402f83e7000600040bd80a3024a38a2051c67508c611240fa8369067a020a006c003016e19c405a85dd085202a4057867302e205e40518ff3051a09dc13d82ef002601b403b800116c62d5c5ba8b5f013e2d8402882b708b60032051c00302f2017c1f3807700ce07d42808c27034601440bc81711e8210a40ad903f1802321c0f88c90813719cc47140838ce628b202fc621000602dc02f82d8801b00c47a94003800219cc00682bd04f6004c00c80030106026c5ae4083800619cc00682bd04f6006400980010106026c5b4408380ee000c339800d057a09ec00c801304ee09f41468ff302ca020c094809b014504e606e80190026097a04dc0dd0c52188404d40a38002028c5b7412981ca119c05d40a380022de422e8b6300a2028a041c0031df90176338867311ba234c1bf88d4800719cc00682bd04f60a3431686210cea18ac214844900ba11dc23a800317ce2f7c5ed8bd502520d345d984e1068213145294003801a017423a8477000608a202ec673057a09ec00c867102721772001c07700ba10a400682bd0ce609ec146825b000631ac094808318422f146378c7b171e31fc15b834101da13140628f728107000c7a18077051a10a433982bd04f6067413b827d1fe6118c0768501190e)) (q (ReplayFast.packedGroup 6 0x2f6431686210ce22f9c09d8beb0cfa0e7c1a28395025104ee5f3800116ba036c5ec8bd517b618b431086710c5604ec1cf8345072a0cec5258507147e290429381fd09b504ee5f38bdb151e2f540288a9517b22f8c15a809d8d761d8c3718bd500a22f6c7d4833b0d063afc1628bd680bf00345ea805117c201ec0018bdb152a2f6433983a317a205841cc80cd030602745e08beb08ba04ec02f88ed1d7504ee5f58bd917b618b431486210cea181c5f185e5027615fc1a6817b82f23cca04ecbdb17aa09a421280cd02c2014403d80a70d761d8c38f81850bbe02745f1805f02f50616066816100a2029c35b876f0dee0e643398f890d3a09f40c28e1d17ad061610f8be900022d7402a82690ce609841408a8716fa034c0f8409d88ee19c42ef85e70bba2fa405a85670a3e02745ef4183800600345ec8bd1019a2f6c0b08bd500a22f8403d8a9517ce3c9c7d4833b0e4505ee028867108d61774162901480bf00045ae80df0426087c5e98e2f17d100360018001001a2da462b805f043a05cc0bd4181807e388a02fc00d1836000c62082ab00a2315c03b8bf502ba033402f8f4f014e1adc3b786d30736061202fcc4117ea03340ae8c1b0556014403b839b0436140462e847700be029c22c8c550302068c5398944830311dc06680512096060202fc477019a0aac33886b70ede1bdc16e85df00be17741628c2e830303340ae86710a3e3ccc25f8bbf01da3e6a02fc6bb0ec61b8c35b876f0da603340ae81830556014416a8f3e801b000c000805f001a05cc27f8b6f02f70e7c06d80551e96065a09cc3950276179409c8c22827719c43398a8715de0e145234139901219c42e381298676292a041c67101060dfc52b40af8ce60da409c40a3800219cc5b28b7106d216b4511400d801a000c31686210ce2028c27f8c47190631fc33e834502760e5452540a380060e7a050c673017a3fdc80b409b8ce62a1428085ad1925017e00183a3001a2a540b2800109fe2dbc6108c4719062fec02883991f7e311c5fd80cd00ee19c40aa88f711ea173c76d405d814200e40698218805719d43398eeb04ed00360018a9502ca01dc33a8673001a096c162827704f609f400c81a7054a00ac06a809b129602ec02f846b08ea30846238c0f18f63d0c109805c813719d4001800d058a19cc13b827b034e0a9401580d50032004c33880b70bba026c0f88e490c15026e0b981c280bf19d4001800d058a19cc13b827b034e0a9401580d5003209f412d8a9502ca01dc4a580bb08ee11d47a180eb0a021e547d3805d81a20e5475d402b801a19cc162827b034e067413b827d04b6000c54a816500ee00ac6108c47181e2fec02882130732033475d904b129500ae001800d058a19cc13d81a7033a00640098671005602a405b85dd00ba017c16c825100d9017e0008b6316be3d9c7c080510732412a02ec019002600040358b66805719d4162867304ee09ec0d382a5033a006413e825b152a059403b8001129600ac23b80bb01a601745b3402b952a059403b80eb00ba034c05d846b08ea3d0c015807702ca2a5404d86bb0ec61b8c17a405d80022d8c5af8f671f0201441cc8eba801b0594001862d0c42003402e8c21186a017c0b88173069a2f140518c7e80bf30d40d18051188e00045b78671016e02d42ee80a9015e0e8c5fd8399019a028482581f1043e320202ec00d015202bc02e817300be3b2c0e1405f80061cb40c0829102f50176338800d016e02d42ee80a9015e000c3168621074601740bc834d0252017c1b48ecb000219cc5b18b6716be2d6c1cc8341145507c601c82d880bf05e405b8671016a177454a81f10bea017a094c003074618b4310800d015e02a405b8671016a177402e8179069a2a540b280770cea19cc1508155025217d402f836905b6099c5f786971705099e02881a304ce3cfc0ff821f06822f32133c1a300a21b9c37187390ec61afc375826b04ce10941408f91014d0b6e3168621069a19cc60c8ef711a5017e54a8c2d182e2fc45dd8c3d00a20e640668341043e397a02ec003074619d40e1805d00720b64305805f00550b662cf806c801b000c31686210ce600346238c3506d20d141cf813b05970e5451542b581a211540534219800238f45b740a1986a311c33a86730df100360018671001a028471282190522060415a80391c910ad63388e25038506061b48003152a059403b86750ce60a840c0828101861e5c4d18501084a309c05381a30ddd0a463388e2501d508663388e250e5902860018a9502ca01dc33983a30142305c60c8bef06d20e6406687af150a109476d40a180060e8c006846b152a059403b867100a2017c28e851f0a4212fc10c80d905220da40d182b5014200e41658bff072a19cc53e843f17ee29ec20a83fd1806159c5fc42cb80aa01443398399019a2a14212806d0422413a050c521000219cc5af8b731ece0e64542842514fa028421f8b5b16d629ec79983fd16d90ad6001800d00a2017c54a83a308d619c428e821905220da42908bf318960e5c3398a7d087e310c53d841507fa40a2148c46b0ce2147429083a3152a19cc6168bf118720e640668291150a109453e8a8d087e30cc61883fd14f50a460b280770c5a18840c186d90e9e1af4053842518d61e04799834c843301440b280770cea19cc15081550432) (q (ReplayFast.packedGroup 6 0x2d7c5ad8051056e01ec0b08341000a2de422e85ad16ca27c47f9828d04fa2d845ab80c1001300c447e400580f601440008673058210a45b8809f08a2029c35d87630dc607fc0ce81a304f62d92001c00100063c2c0028be116ba2f04163857317be1164004805d013a09147d28062813b2f640008b5d17b601643168621073e05741ca8bb3068e0cf41078935034a089c5e9405d97b215cc5ef805317b63c2c5eb82b300022d747818bd102c203341cc805d042208f47e08eba80bb2f6c5e88bd907320e8c0008b5d1f5a2f647858bd70cea2f4c14f827f123608ac2b48be8801300145f080031e162f042b98bdf075a11645ed8bd7056600045ae8f0300b2090406e84290ad22f8c5f48405001201745e8400980a605840678f46800b000c7858001001200145b48c57185e028404e82450a0231740648c610b5a04a204ec005000600240508c411e1630bc62b800116d2016431686210cea0e7c0ae8347014631842d6809d181a0a7c13f8227123d0276000809d16d1028e0008b6901b6016416381f5041d0286000813b16d10016004817d00063c2c3388675027204941b480a1000a091411e839f053e028c0578e250c1603240758673072a2102075c673189e02f462883810bc22a9a064c2c71f49028e3398c470146303a057c36901d614043398c1101470e5413f899c814304941b481390012000c78580590c5a18843398005014605741a380c9014205ec057813d178905ee3398bcf072a0cf4515415d9c8e3d2474f40c9858e18b43108673068e15a47d284630192311c09ed045059503263398501019231347d18932814704e41cf4005827200240018f0b014600047148e3b0009028e0008b6716de19c433a8b790386389430380a2824b000c7858139046205940048f03000219d45b28c2d186a04f4108823d073e0a7c1ca8125170a3d9406189d70f32109475d413d801200040018f0b16ca036c02c8ed900063c2c09c8c2d00120e541cf8c350ce219d409e8c3f0a0230ec7128607186e11242f28ac0827b04e400180591e1600241cf800116ca18b431082c7027a004c7a4820f1c8e0d1a09ec0011e162d9406d8f148273000c004813902770904070805900e104e600084ff16dd017676c805c81930cf4231405d848215a407082bf1e16016431686210cea0324151830300ba004c75583471fba05c405d40c98482027602c8f2280bb09040708f148013000c7858f0300b2000433a800900ba2da462b8c41185e027463085ad0192037c094806d007a00e47a4829f1eca231a094cc611e1630bc620800116d219d4122823d0c0a317c606829f0bc609fc4ea40c980ba315c0018f0b185e3c0c004809d18c216b45fa8c41074619d43038c590bca0e6c573409d98822fd4066815d00022da478582310ce20b1c2b9806518aa014c1d680a70d761d8c38f809d08d617742ef85f518be0fac1ff8c53007e389c108823d03e5027621684770439017600483a300063c2c00084ff16de01745fd409b834a07aa006c0cd01822e1a004c00300b200043148621057e0034004809b16d20904094809b18ae000c7858c2f001231842d6800116d2037412080591db208da04dc009001a000c15f8059000218a431084ff16de0904094800d09fe04ec0008b6f01ba000c0048c831e1630d40b2838d1e0619d404d8c7b0192180c22b80a70272027209dc04f00a62f140bd8c6e813b037412082bf0d721af43b8874f0dd21c447f3809d205904e67858c3500022dbc02c81a1181e00f416c41298252304c04d412988d2037433a806d002a00e401f86c51c42112c2878494813b0374120816500b20e4c359833905b2004c755409b81ba090415f83a1060d00260068003057e19c421484770ae617742ef85f70012315c0328c59014a31540948c5e8013000c15f8671001a11dc2ee85f70bbe15cc2148f0b1e0605940048c3518f603246378c810566014c22984051ff900260b28003057e19c400684770bba17dc2ef8573085217147858f0300be090406e809b07420bfc13e8139056604ec004809d17fa2fe482080c5075a10145bf83eb1fa61c745f6877103421ba47f3409d8852037412080591db20272004c27d001104ee2b98477009e014c5e181790db500261b482b30136059405386b90ee21b3c3748fe7001204f209cc09b1e162fc461b8c3d1866033c094c40500a60eb44a9409d819e03045c8409b88b21144638405f80022d9404f8b7116da2ddc159845100a60eb42028f46801b08a40018f0b0ce219cc0068bfb18fe30d41b4805f190619f41d083971515017e0008b6f01ba090402c8673085214b40348f4911c900360018f0b001a0e842808c0118760da41cb809a801b1cac00182bf1e163c0c21481c301ba15cc006805f013a09041d083070bee07ec09480cf0a023002094c0a70d761d8c38f86b90ee21ba42808c3b192231d4348840507d50276159872c80bf0afc22784590e250036296867300a630cc1b487b2800718b431086710cea000c0068bdb17c22f6402f81291c4a02745f58607068a0e7c09c409d97b219c47128be301a211440b9800116ba036c5ea805100aa01ec5ed8a9508ee147428f8523097e2f941cf809d04be05a45d98f331c8e2f7c7a483ad080601a447083e904220b140fc81a317ad04a602f800d17aa2f8403d800317b6) (ReplayFast.packedGroup 6 0x5a402782ad026e1ed4066800d186a27c413e8f190a12173c63f8c8302ee252a006cebf04c23bd2004c003026e18b43108ec1068e1ed400280010ce601ec004816f1de23b5c0a4814b002e00341898b6918822e245d3804f01b6030c01780351e1630bc2d6828118c201fc163857300ca1ac405d8c550ec611dc38f8f3b18b900d6001800902de3bc40068b891dae052c5d3802f026e0c4c0278005188200045b486730292007403d86210c52306c19f821b006a017c61789f104f63f64162824b0aed017e15580c31d7e0a047eb4035801a0014620821b000604dc189833f00022da4339800902de05240088ef10c5a1884760834700d224e2006c009000605bc76b814b1de204dc31686211d820d1c3da8005073e19d40648425001a3c2c11882a1006a017c031823d1eca0cf4033c6710ce626444c7837f1335018e0018ec1000a0e7c004816f1de23b5c0a581370c5a18841a387b5084a00347858231006a03243398149002201a404f405f80063b04002839f001205bc7788ed7029604dc3168621068e1ed4212800d1e1608c401a80c901b619cc0a480170cea02f419e82c7010602ec2358448806b19d478582a100f619c43398bbd17362dec5dd8395005e030c14080a5136a26741c488fc801b000c31686211d820d1c002839f001203240b78ef10cea0e1c0948082801301ec00181370c5a188476083470f6a00141cf803500ce0844004831317ea3104027815f001a306c785823d046230bc60685ad04fe31840328f18801b0e6c09b831302be013c03d87b50ce60cfc1558a2b084a3c6413e826113e230ba004c0670422000c002803500f604dc31686211d820d1c3da839f0cea10940068f0b047a08c414f806301463a6c05a80a100122fb45f88395067a09fc4c8400982d2013c11881370c5a188476083470f6a0e7c0048fb500bd02863398bf3185a0cf405040a382d208c409b862d0c423b041a387b5073e039c07880a300be2fb45cf8395067a1c0a02fc169009e0cf402f40a382d22fcc6058ba5067a028a031c07b1d822ed45de80cf07320292006c003026e18b43108ec1068e1ed4002839f084a019c108803500f619cc02e8387152a018c00680af016a056c0bb80eb024a04e40538ee900bd029e0ad8bef173e3b340748ece80bf19cc06683991d76029c51586bb04c21d8c5d186c900bd04e600186751f6a04a622481810895049627d8c4c81d73b045da8bbd019a3ad2057c0af00aa19cc76b814901e23aa40ac406d867e086c49a40678006001401a8003015e015403380a900d901a633a8e270891019e00180af00aa19cc76b814901e23a840ac403580022da40348b66801b3b0402e807b042204dc12e8a95084a109c0678169006a02d40068bf317de2fb41a08eb71d9a1b9c39c86bf0d36029c061905101d2019a006c169152a3b0402e80091f6a03aa004c00d005600241cc8f651d7500265c38c0b185a0a0c00440359d82017454a80cf0ce6052407380f1024a2fbc5f68b9f0682067c01a81f7001e3f0c37341258ce605240788169152a3b0402e80eb81d603341cc8eda81d7017460c8ba518163bdc0cf8ed100bd033e7608bb5177a2edc0b080cd07323aec13e827f13e22eea034c2ad00d1032603d816f1dae052c7788ec1000219c45b38b5b1f062d5c5ac82ad009e05a401780c900fe1abc3b886b904be029c5b8845b1c4a2dd2064c00104fa0a044f88b64814b3c2c02987b7178615cc112406980f63b040008b671ece2d6c5af804f02d20e640348b5901d202940bb8b7508b63b6a052c0011d822d6c027807b0ce205fc36b86d90ec61d3c36486bd0246029c25f844f08b6147c5ba4069800203c474d817709f62dd202fc0e9024100160018ec1026e000431686210ce60014785806904220cc411d8241068e2da45b78b5b16ca2d8402f81690b5a0cf40b78ef116f23b5c0a480a50296039c1c9870316b101a6002805900063b0431686210ce601a40b78149003a2e62034c00500b2000c000806916d20374057806c80d30014785805900063b0409b862d0c4219d41d083471fc21ed45748eab0546017c00980d700d9017e0028f0b00022dbc5b2805f0b5a2de2033c035001d017e0008b5f02c201ec7858573085215a402f400580063b0409b80010c3218b43108673069a00140b78ef11dae05240a5801d019201a4033831316d2306c5c48ba7185e091c7de8333181a3f6419f80ce80d7007c00883e080cf3b0409b87b502de3bc43398149003a03240338011002e038403540cf865625fa064c6731f9901a63398003000a05bc0a48011002e0384760862d0c420d3400080c900d22da2064c67302de0524008801701c23bc409b87b51d8201b403340a58cea10a4224808280cf000433a8b6316de2d6c5b283410b5a2de42148449105d00160018ec100ba04dc3168621069a1ed4000800506262da462b8c1b17ea057c0648211049a0cfc03389f1057a0bbc386406780f6306c0338c2f1d7e16b43738c610e7210a435f8c59014a1ad2064c00101922da2002c0031d8218b4310834d000a03740578e3c819302bc06e8eec815f00ec33989e681430e5c05040a3872e1c0a050ca2b04c22642031c063013f0cf4041c0831475027601e8e3080c72ee45da8397067628ea02ec04f00a22ee2002c1370f6a3b040008b6316de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc33c45d38ba608da379c4a10de3197c31a46ef8a661502376c65904491bae32086648cc7093410e804b0cc51ba632f84d68cd7171c299866b0b5d1b9e18e810b048d1b962e0808f05411b8e3aa839f059217aa36fc5bf0cf11b7617a87568db3074c14e46d7867a35ea36acd5b0676351a369c64f1d0d1b46291822484bf195412f46cf8bfa0e7a366c64f0385185618183a489d713ac30a447988f208da365c5c504611b263188e648d8f0ad438046c589ce1722361c5330a851b062c385428d7f14cc13085b08d7b009c02646bb84c20dc42d886b985961c2a35bc09d07491ad6195877a8d67038411d81a5057e07ac18186b18b6e19e20dac045012906ce0d981b50c691abe0708173017509ce15e828b034e09ca356c01f0d26383408b46ab8d5633cc1108d98807b036c01e46ab846a086c1198cdc8d4f1dd43b246a380ae1a8a0b6c4a102d9151629985448d4b17ac350876c8d47016c26c469b808e046a34cc0fd02911a5e65785ad19551a5602580228d2714ec16bc65d0c6900e615482d700723f8a348c5b10d1b096c0c142d985b21dfc39a82cb0b8e16bc306867e85330a64184c0d701290c0618480ab06011a2e18f81828d13023c0ac4687867a351208ec62703e5046608e801102311a0e2e386808cdb1894743466b8a820bd43a54669837239921f2c5b70c150f6e1ed801507c9199e06c80948cc70ec41ee46198c6207fa30ac6511d0d17ee1bf836e8bf3078412345f78632091a2fac31903e5179e1e981f48bcb197c27045e38cbe0d1a2f0c1db03e1173e12686390b9b18a433c45cb8c5e093410e804b07660f722e4c4a1043d16ce1e981fe8adb18f433c455f8b8e16ca2aec1930741156e29c80228ab3074c21440838c72020a2abc10f03e9149629c85370045142629681918322062c05d45018222091a26fc2f30745130e18c818289830bcc30344bd834e09d225dc11103e112e63b4874a88ff0bac1cf400988fe002419f8d9c896f14cc2da416d8222087a0b3c16d02c6059a0b6c16d1a6e05ac6b2416d82d205940b68d3882cf059c0b28d58896b3d8438e448382da05ac6a544818902375c20b8dc8890310042058dce88ff00246aa447d8b82112a23cc5190cae08c2231c1e903d60c6c0f9407f818a00cc03f445b860602e424b44598c2e19e222bc56d0ae218d222aceb102a2010414c82951d2a0faa220c50d0a510eee1dd83b90c690da606e8368885b12840fc406d872e01b2214c3171cc9109e0729004884b195c2868224883705e409743f9858217dc18143ed8bfe19e21f5c117023a03cc73243e981ba38f2199c3a906650f9e2dc86788793012c1ee43b79ec21b521dac38707c10eb61d7817e871311cc0bf428d87120a321c5c2ad0dc904161c5810480c7035403143ab8bf619e21ccc3af07b90e4601083de871f393c0f5438d8c6e19e21c5ceff0d850de61bc81e6866b0ea419a43898dca0ab41b1403d807a3bb21c3c3b5076618d214dc0430536110c04a4381853619e21bec0e309290dde01e8e3c80c7018c24b434b8262197c1a243438686189c1a5437580ea23f21b9c0510e450da601d8e3c8683116c79d43378b023982030c41d1cb10136026806083ef01440fb433580a60faa03fc07500fd0cce02983e88663014c1f64123809e048a093c04f024d04860278120810301d4040432b8ed61d82189c76b0e650bd63b5874085bb1dcc37842db8e2a1bd216cc73b0e6d0b2e3ad874c856b1d6c3a140c78eee031a159c7770e8d0ab63a7870485571dc436e40c78eba1852007c699001d01b6063804d00d90a461b4816505660e2a146c0510e3109ae076804f1de509a602c8eaa84cf1944335425f8ce23a5a12ec05b1c41093631c8558848f18f419a420f80b2083a11bc6710d1908c63388688845719cc1ba42298ce21a1a112c6710d15087e31d84b6825f015c097413580ae04d2038c05500e104ce02b81328263015c098421d8c72155a10cc6390abd084e31c855a83ff18e42ae41fd8c7612f20fdc63b097107e631d84b483eb18ec25d41f38c7a0cca0f8c63d066d070e31b8668833b18dc33641858ce60dda0c1c67306e505fe02d83f882fb108c001417b88a60f220afc165151d00060008f7882bb193c333413d8c7a394a09dc3b71c9904e601f8e3e825300045bc412580022dd2075c00116e5039e0008b7081a700045b740cf80022db2066c00116d503260008b66818700045b240bd80022d8a057c00116c1029e0008b5a814b00045ab40a380022d72050c00116d1027e0008b76810716f433c406d9efa0182034c17100cf015c76940658eb61bca031c4410cf1017e2e0829e801b0cec00640399e3e1ba201ac03d1c7d005e0b985230331003615b805102ca1acc75f86e30ec61c3a004c33b067a350a002c00116b60cfc5b14003800218b431086750ce6000c09b8ec1000a0e7c1a387b500122dbc62b8c47178a411402a8395145600347858c3504c2019c150829f0072034c777400d8c5a18840018ec1068e00141cf867300122f148228c4718ae0e545158169009e0ab40008b6f026e1ed46108fab00da005c5fd816f1de23b5c0a48b8f0296039c0618bab001a1c0c61a8c0f0056092c1628f6c802f00240028c471f5630841cf862d0c42000c76083470ce22f148228c57072a292c3398a2b0f52) (ReplayFast.packedGroup 6 0x1c4613686fd9cce10bc2188471077e2682303c94304e909b638888cf0b72181c13686fd166a16e413686fd0dea185c5ae8b6884db16e44bc82f30b7209b2303c8cf0b721c4430386fd1419181e2dc839305e625643038a0c919f1c442178431017211942388021098209d458e84650d16233c1a98a509427127c4df48cf919e3b1450644c18b761302388c85b11220d74388492b8b5e3b0c3a74711942628344bf89ff0b7214b44958a250e22023c467492b8b7227ac23886030b3e24aa5bbc5b907192dd62dd86f496e315d42bf859f041d250e29c89428dfb25fc76286fc92ff11945b847118866289400a86f50e2225fa574c3531329123e1048ae884db1b94136848e96e702e4010827496e3122c21746fd8dfa1bd405c80b70c3e39f40c18143003a09d24cfc0d501211bf62198015133e1bf40484b6f86ae26aa5b6c31f0d16194c3bf834496d7194c1a2479f8c4a089225cc4b90b5d156e10c824d07ae156a303c48b0a5a1e7c30389ea96d30d4c52d4b6785f20e7a5b2cffb0c152d8e2d2860a96c319741a44b5d90121a2a303c6f50dfa187c0c68e7b01762d743034b5f891614b25aec2c503052d6e245852896b3122c30142fb85f60b9c05d4b158cba2c52404c77f10112d5e326822896ab297c1a78aca96a70d3c5284b438c4e070a59ec5a903852b9e010801515cd2c562ce81c295df18dc37a4ae98cba2022573c3bf076207fc10e85a503cd28fe4ef89e59426279456749df947e277a555cb370706296a554c6c706592a9e06c8092924b0d644924a9f8a6a165c126495988ca25624d0c59d13412a7632d8574952f19cc18f869293cb0d3c531493192620d544f24a9581ca0e8a548c6710cae18d2547c46509312a36327857e9517196c2bf4a878c763972540ce0d03f2087c1d88109004529ee2c0866494e7160c2c489fa929710cc232844c9177008c08a88ba8f4f007c219474b8b061614588455787aa155a17ac74b05ea1bba3b9c77312961ee41a987a694d702dc0974a57803a007c13d80b9086528ae05a80b71455294e00f8015023524ae1b0892a949700540f6469b8d3605240ab4a4786ba216a51fc35d06a628f24c5c35d10c502ce00d80b292bb129c011448f891e0bcc4c5895d003610ca51dc64907061a024efc9eb06ae277a4f0c9e113dd123e33984710866006c1d8874d091e02ec33c813f12fd02ce0598432946b1264071815493170bcc260895d091e262c09f80ba945f19641144a2d858a08da515c27b004210ca511c5350b3615d250cc34713e305d407b814293cf038c24c49e186ae27824f1c5830bd5275e23885dc93ab166429a89a0939f1d542f449b18b321b32360c5330d81268e2718e8e9343193c2ba4337895218d2030c33700c11796254812b0bc9267e2458a2492f30bcc4ae8433003e25e44c5c6730cf225fe30f822a92f3050c0b783a292bb121c4acc4710c0d0fbe1f7839e92a70d7c3f9494b86ba1eae1a787aa928b171c2c187849287069c0ff493d8dd619943218a18926705fc2bf491f89c63a1a48dc5c71d4d0b2e165877d0d01240e1eb844c91fb2d0c1a98a6a91db0bcc1cf479d8c9a08923cdc8250f33204c1ab880e8ee71e743d183570f351d8623d87988c27103430944218ec21082379c63b0de5020606280808683014c1a0416182ee0582017c02f0ee5238e0b8813091c30e0c745407780ee01ec5f08e6700f22f5c7858c851df905163398147003e0514469c0b7118f10cc00146e182ee1b82461c2c31c3523066dc8db30802338a45dc3b103e9220e2cc81c290130c7c1a246c1837e1b023dfc4ed1d0d1eee164839e8f6f190c33247b58c8e19fa3d9c5a10d991ec62cc87408f5f18c42bd47ad863208aa3d4c23b1fc91e961ae8810856f161415b4799880e1dd23a8c65d0a6a15d219bc751066d1d7642b835d102901863a88d1700c234723a8c75d0ea11b7615b8b0d0b22257215bc5930b1e25e20fbc6dd0bd5067e0cf82b703ed1e5e0d381ea8f2b18d41c387918a7a008a3c2c6411c2219fa3c0c3af04b91dfe0d68e728dc303fc0a442ab81b601c20b0c46f0a3901b60b0806c838b067c0fb81c505561b823bbc4ab0c691dd63ba8413083237f23bacde7083e37aa3b9c0c101011dc631781f48edf13dc25081f48ed732d465c83fb196d1d8e1fd8cac8c271014309441584c2382a204c409082a33fa210c7631bd210846f54763882e10646ff4761880210342058df48ebb102c203840d1c051d6e68783fd1a0d0156059805500361d6621980d382fa034a3abcd6d080e35ba3a8c751083a107c6ff47519bf610846fe461387fe340a2bec5ab0a6a07fa2bcc57d0c4615e2307c6130c1e131a2f3c4a10bcd1d3e320867e8e9b1704047844c8e8f0dfc74947438382151a3a0c64d03851cee2db821c8e7319440e1473780b6015c25084dc8e6b194c0e147338f0a1e341aa878a8c3316fc0f086191cc91cbe2de856c8e5b045c0f8472b80b60164394c5350af51c9e02c805706851c8e18f822a8e3f07e408d471d807e01ba38dc7d90e331f2c1ae87c48e2b02dc056819a8e27196411841b18362083a388c0d5029a0242387c0f300260c6c08a470d8c7a385237ec1950df91c2e0aa872702b11c1610583448e0704c41a646fd891a14b237dc7670df31cfc2a046f78c9a3a142f8819c8deb)) (q (ReplayFast.packedGroup 6 0x192c19546b5861a1ad25c4c3190f5a2e240f946b58d6a2e925edc67f17ab3d7c361468597b23b0c342407d80fa0f0c2118bd497972ee45e58e0685970b2c5ec4b2396460d3c1ad87e097b314cc2d846678cce05525ebc1bd0fbd2cfe2ab83cd167d2f5623d8446978b0c945e24bd3869e20c25e8ce8508ee1e725e7c02109552f3674282c509852d4e5a989fe979706e409e4bc9870e0f7a5e3c5c30cf12f1673a8e849787136c26e84730a392f0616381b0977f087402581e68f3f19cc3cf4bbd894e387a23cc4c308f209d40d3813c88f302e4162847897770d644154bb984b6130a548c4a715212ede237842e976b076c1094bb3894e18d25d8c465085d2ebe21183c308892eb608681e5048d2eae5ce8ba9808a055a5d3c5c714751d4e16885ea877f0b041cf40b381660efc58c46918eaa1d4c3a48e0f0cfe1834348455f8eaa1d24346855e974b171c324867e974714d41094ba18b6e2a7a5cfc5b704312e760a9815701aa02524eec03f04a50b5e31c853505ad24962d281dd0431248e49183571249248e491836113b9240e73384d6811716f40458902973701a428d4b998456061419280b0972f1d7443b494192820d3c1a88956926b0d741af835312692e561ae835f0fc92e4e1ad87f68f3729243cd4b918b1e1fd2058c0b116e52e2e5948b3515ef139457b4b8182fe15e23b4c76908992dfe391813f16fb04c41a147a18f422dca58fc64d044a3a1423b8b1e926315ec2ba82070bb902ce059892f8632249e08881f281670efc0598a028ed310ac24c474f926227ca058c0b104e9181e303858f0b22249a303c92f0b2a27ea2a5c9f90b1e287216cc4f703f102ce3b483d907a219cc05986390a96193433c854f05b2181c3958b728a971da41e883d90ce602cc31c86790a9e152c3a784a10cae2a443958b3e8e9f29bc3a74b7b88ee390a5b9cb3f00462d1e0a0822a94df1c8c0a08a6e968b21bc272889494df1c8c537813f02612cfe192832700452c8e41583510fc92c3e5c48a2f8456189c5174a4994f62922535ce67085e29ac2704a7b87262e0c1a7883c94932e0c433494b82a6055c06a819a928325041ad8a489257252c22547698ed202cc53d892b03f207d4084900b14de0efc0598a5506a2229c58787ee963f14640bb814e925729ec49580b294f71da4059879d114d24ae250892a945f39f40c287b5858a08c23b4c0b30ed212840fc81f5021229ec3b484a1016618e43da476981661da451781f903ea042453dd00b170a29be18f865917160d32517c769016624ae3198625045605dc28c847704611da605986390ed21ed65c28673063e28bc32c879f830639dc31a47698f3e02ca358c6390d611d3e5c288a68c0f18e433983250a7218d22f2c14b045514c60c783a28a07197410485350b3615da256c5b707190b6631284ad033902ce05983bf05b10de628387b485b326c459240b381660f4c43f40b381660b641bc887e8983171c3b387650e92383c2af84fb0e9d0de62de844b06a620d4391868b029a181c15e839c85b30efc5be426d894213a40fc41978af615dc0b0c47502fd02ce059846f02c214740a7c0b51cf902ce19489b1032e02cc0a78b4706a629c20a7c197016609b42508e67029e10bc21880b7003e04bc32d84e0829f128431c86730b7a0f4c0a7855703fe08742cd865b1c9e079a136c8a3032e09b42118379085e2c7c05c849f0a0e39f416c81370a050de6451819704da171c05984230b7a0f4c2988649029e16cc10e83530b022cfc2608e6f0b36127c16c850308f604dc5c383788a630f4c2de842314de299c2f2850712561d3c298877b043a1da47048a7a81671a2c059842f16e610c2136c673164616f41c68b4501660d4c536414f8c5e09b2059c3d30b7a02cc391868b0282181c05580b904e210cc1de8499029d2026345865f10112d2618f865916fd0efe31c83be961f169c3a04b09876210c245dc8bb0b06163c58448bb9692162458746fd8c82191453b43bf8b7a1bd2136c3d303ea16f405986310a720efc115843301e202dc232814f0285065e136819716f21bf20cbc26d0c7619cc059819712fe14b45bc842f086202e4010801f002a0ef41d88b811175065e0cb8b7b16492e3e308832c9713052c1d04b7f9012060a5b8c65d0a7a18d2540c0d7012113062838b3e832f2dec21883bf077a005400f8021085e11c423280b916fe02cc733826d032e13045c482750d1623445b88a80832f2dec21883b1077a10bc23280b904da18ec339819716fe2dec21883bf077a0054010842f08e202e40598e6704da18ec4688a81152e2dc65b8865b09ed2e2e3bf8182970f022c1ea844c829f155c01183b1089a053c0fa4b7f816609b45bf8b79085e10c42328021003e00541de8b8717133b1445d4b8796f210c4010842f0172119423884c104ea1a2c5c2c35310692e0e1ae835310552dfe5bd843107620ef42178465017209b431d867316fe065e2968197170307d40a586790b7639f25bfcb7b16fb0d7455e45e58c8217925a0ce190cc91796733863b0ce6190c3228b4114e2128418f8a970bca1bcc2ab84330a7a39420cbc0b7032d2dee1368b798c762b9e2dc86f4934314e40e5824c92f316dc29a85970439250e32d8634832f02b423281970a59233e1e1810303e91c462db8ae684db1c442dc8aef04d9) (ReplayFast.packedGroup 6 0xd0c4a249cf803602cc2768617139e02cc00d84ed0456139c084813f0262060c3bf8617068628ea4e7c31f147526ee3398a40931b27cc513898d13fa23845144945803602cc276861714751bde4f981c1136509c630b801b128a09c4339863b0cf21bdc5a48a3a92db3a1c51d4271928a19cc059801b0c7619e42e180b10c66087c0fc8557079a10f45cc814b0a5d02c605987b90306006413882c5046218940fc8557079a02c200cc01912d912e625c814b0a5526de3138e8692db23f44afc5290a5e14440c849458166006c212861709da29bc51d45af8a6616ba23cc63308f11a3623882628d0b095c1bb82508c2f24bc00d411f8c8e047a2e9c5890b16160c4af44b983fa10f42944019803209d2144c1c10c820caa00dc4c700360a2418c831f13bd0a2644682890972006c2e986850d1a006c30b835d13fd185e573861716b91a362e98ad113d626ac32081c106561624557468593be174e31e8ae710f50a265a4801b0972277c34285d30c7a2b9c330828914a11a162e986848cd31a345ec44b98972006a260ca2f1cc912e644685330cd213044e389c90b0625142e386eb09f612e2260c4c1111e160c16888930efb171c35286ea89832b34568855f0b0619042e386eb065617ac13f84c08cd31df42e9c0b3084a29ba189c50d0ba5006e00d8313098e0c7c18c89e4862702cc275896d016619cc1c685c3063e0c644db831303263c6c334431392da0c6418949b792da19cc1c685c317be3a124b6c0b309d602cc2ae896d063e0c644c4cb55141d25b6059855d0c3e2b9c18f831912da26ac4c2834f132525b640c869197a62b145578acd147a127c2c286908037006c3d1c7a31121259e39f89ce8c1f19241c1860e91c3161416885c70abe17aa3d1c4eb01651e7e2af85e88ef71e7c3d1401b803621ea334c66912d6283c1a88a5e8cd319a44b38a0b06a22962334c49f0ef6191c4dd89ff12c629443348af28ef7272457f8a1514ca25b42c686918c962652334c58d13290c4e5b68b531575006e00d83131121053e09f814e8c1f171c16886810cd201f2189c313098f15740594313911a19cc5bb889306262b344e38b2d0c8e141c24f8afb0c1e131c0dc81c11cca2842307c8e116da2982189c5330b8e26dc2c2855f0bd617a43488a13137e191c283867f0ef21dec39f875f06261bbc1fd860e8d2326241688ac48abf171c34884fb0abd26262c285c70c8e141c24f867f0d221de426385eb0e9226224dbcaaf15ea26dc323850713a206e40e08e6513ed265629981c1061a2f1200dc87b0166006c2ae8acf132a19642964995959e2d74296c28914c5006e0598b470c6e1934115801b0a591ee609f822a8f5728b40c1479f8f561ee2296c79f0461006e09f86730c4a12ac00d8387077a14b43dac7b5030514b647e8447029a021c2968511017523f6246848501751e863198b3e8167061405988a088f32cfc0fa4185830a11e418c831f0f4223f450d47a188f20c2c31989950f42138c10f81f902060f0c4f08545100d1e864f087a115be265423c831f15d207041a98a7114aa19045bc832b0b0629b24f0c479063220723d0c7a115be11e418f8b848f4311e418c8adf132a0c7c192863313c22c3c50181f50aae0f343d04995932a11e418f8b6908f20c64506454583822aa42a24a6b976e29aa23ccaf710122b7c5c2847895ef2b7c23c8b8515c31a2c3bf8b4716fd2b7e0c288a6943f196c31a87918a761e42263c7790ef61cfc18986c3098e1512381cb47030608ac3bf813f0e0527462e382d100fa19fa23cc47910391ef65b88022823f1cc424f85070992047c1a64479924e228c5068a1f168e19cc23c89d115be39944f787bd0fdd27be1ac88348f7b18f43de89ef145d2b7e57b8b2888f3287c23c86411cca06e4195858910dd11e623c89271039299e1e681f488f311e459b4a1f830a299c50f4ad380960f7c555c02103d5299e493899494931ffc1ab87fc8bdb06f42f64a418d262dc45b94a3b94922092263c3ff098d28be0e481d90045253e115814b03e51a163428a3c9277253c1ab893a944316e422649d186322d1c4e849ef894e14ec4a149d3894e1a4a4e8c68b0efe2d7432f8b7e939714ec0114995830a2cd24c4c27f17b124fe1ab8aca85eb0bd45ec477d90621a161ab885a8bdb162c19544799692061459a8a5b08f20d4c5064479945e04fc23c432b8cca3864361428986ae22420c2c0b31142228c0c28267111107de2c382d503ee1b0a0c2c87f163e2db4299867316ee0614454832b05122622195c89516da19cc5bb8533163e22a4323849f0a0e17b40e086850cfe1de43bd873f06561b0c53685870f6624fa342c5c7114917b60c2881c8513272c4ca86b513a106165c48b6d0d0a2f84342818516da19cc5bb853313de0a244c489d3139627444ca85c7093e28ec195877a85132f441688a210b8e20740e0807d14760de4533407d8a661de43be873f05ba1d243508545051216bc03e85ec944329c41a78a2093df2b8456989ef15be290435ac647093e141c35a46858632249c58c8319124e2db40c2867316ee2b1c261825b15562ca459b85070d092f8655e8a03069e29525e8ca6d069e28725e2c0c70e7a1b0a0c2c185027e1e745e88518830b08ac5e2818497bf17c43a0468596662cdc2e3868497bb171c165432b861a))) (q (q (ReplayFast.packedGroup 6 0x260e2188537076207fa4c0c2f3054925b61af87f891a7008400e88d30291253e088894183ea24f631981f2926b07d431286331c1a06941a249298c721bc431c87031779249e02b8022887710ec4bc4923972a204a378c3170de1247e075856c91c30d843fc434b86960d0a45cccef1b9a10046ea48878862000a1ffc3ff1a1920262db86390f551ee64ac842e8f5718b433c47959c3e1dec3ca47a38cba0d123d0c65d0e9e18d23cfc3af0ef51e661a480fb81f618d23cac10703e51c0e32f83368d931b2412646f7820e008a21dc7030dee0ec421d81b5015a10ca3bdc31b063a008a3a7c3210e9d132e26586348e9f0c8c011473799da13146514703811e2c2437b46f981d619e20a6c14d12951bde2db86390d451ad606986788d571b9c123831b004517362e6824c8d47000c33c413f827e219a348c65f09520c8c31a46699c1a008c084821e8c2f023c224460f8c660d122f6c86911720d744134397872a0e5c6b445e586f621522afc507112914364128b9310cd131e1b087de8973219c23cc83d06aa1fda220c35706c21f8211ac6ab047208d41118cd088372c8c3ef43798ca60a22079c0f301ea18d2144c323068905360b98152816303c40aa4085832202ec042870a80fb143c09684e08037006c4a0874e803724d44914019898e006c27180b301620c7c00c85b9091614bc0a685288033006c27180b10512110400c807d083620841ae8ad509ca2aca03ec01b09c602c400c8e8f1165006600d84e301620a24220801900fa106c1bc8479097213941ae898689730d744c04479935a13944d3407d8a66006c27180b10512110400c831f00fa3a3c4e689b913b6276432385850a0e171c3cf867f081e1be43bc44418c760c7c2af80b286f30c7c1bc844106ba285c27289fa88830d74220882686f3277c1bc847903821b0c39e82b309722ad42728ad68973171c334447993da13944f443799572139456d407d81622024058807d0a1a22da03ec4b908f2006c27180b100320c7c168850d131a070445c88e10b8e2c0c03e83788973006c27180b109723a3c57644b9803602c414480b309c618ec18f84b90abf1b14250865f021e1cdc4dd44b9803602c425c85c708f2143437b8ab715b21614323850717b514364d1801a8973138c00c8e8f15e111e614480b108370c7c49342898162202400d80b109c6006418f841b10060a2409f8893111e110616885c70abe278a20dc4e31d1e224200cc31f01661a2c38987b9058a0062058c01b09c602cc05885b909162b9c29785290c3e0536115814d064b1124512842b1c9502c60588325125e19b2192c3250cda02c2193c7790e7e1bba192c325149202c2192c0b100360c9444683190bda224c42d88e1111d0c963368319124e02cc27183190f72053c28684410f561a8c47e428995f21394595414f90da1394443413f955e139456240b1827e28ec00d84e3016619cc1c680b1123e1894313821f03f217944e740b18162053c09f89c5016613ac29989851392271c4df86b51325053e0598673071a02c400d84e3051213ac0a780b30ce60e3427584b8829f18cc19283270aae07e41e6843d1ca214a40a7851e851302cc27580b1027e006c27189b713121a445088a1513ee23844f540b1827e006c20d84e313ca02c431981f90ef61e8209fc01b125e11e43d1813e8317196c2bb413f89c60a24059818b090a0c64115852b027e147a2f6caaf15f629343078afe88f324bc448841b8036138c71b42898632253a0c5c0b30a5e0c64059818b0bca091c13880b90a3e14a2138c4bd098509b66af8ca7080e35720a5c3510fed006e263801a823f137420d84d68037006c18f826d0c2e2e0c18f8798803711e408f801b04e209b4144870302950a264b6811e82972b845c1411f803618ec1388ae704da185c144811f0f321c0c4e885ed127a1d9c39f822b029607f41e186ef140917b62c485ec8e0718ec0598ae70ce61b14250865f021e2f240fc45ed8c762b9c4fa411f8166139c3cc89f5140a162449e8765141219044c18a010bda197408f892885132d243cc411f8412047a138c01b0e0609b423c89e104e20a24138898b04d90a261ae87ff051221a2381c26d04e20d744ef46fb8c82191453c427188f209b430b801b04e227844108a730a661c0c2e481fd127a0f0c37d4703968e18ec339810f0e06128432f81f90e6e1e52381ca73127a1d9c39f86ef07861c0c0fc49e18c7619cc0588bc693bf16242c18ab492db2e0c136466d97061e6223cc0b30036139c570827184da198430b879a84db185c23c826d0c4e0c7c4b6426d803618ec059826d15ce11e433982710d8a128408781f90cda197c5e4466d8c2e19cc00d863b04da02cc57382710d8a043c23c84a103f228ec3288bc884e3006c31d826d15ce2214138847904da006c33685e513a302cc295852f029e122428f49458c4a07e2136c26d116609c44a2831f04da219c43b88b71172238440647038c4a1c0a4a2c617147609b623c89b7016619cc1c685c308f2006c11589450d8a09b40a589cf887a14ba4a2c0b3003619cc1c684790b8609c425cc22b097204fc28f84850a5e052c336c66d043d11e600d863b016613b423c8ae7110911e600d863b0ce62f1c4e7801b016613b430b8945063e1dec23c49458166006c2738b470456060c09f877f0262) (ReplayFast.packedGroup 6 0x19545398fcb0fdd0bd631e82879cba061654f88a110fe1704143884b030a1f52143c87f0b82201c4518261050e22541e1825f114a2a7c45086551c6e229c2c186cb05e90a1e43f85c1100e228c12f88a5153e228432a84e3050e207449388a70b0619dc0dc8429027a20d4425864504c219943b387490d962f62493c287103a21fc2e088071146097c4528a9f114219543c787410b0216843f781bd059e1b0c3a282db124e20d4346884b030a2f344e5835510bd272e1d082251cb61abc1cf49278f1e29bc42f8e0704b60984345884a850f138c43f85c1100e228c12f88a5153e22840e08677114e1d042c085a10d861fbc1a88745059e20d416d828716da09844254895953e228471b88a710fe17044038a6d0cee06e40e0881d1cca18cc53c467794e61fbc54f88a104be22942c188a30caa19c43c7832b0c8a190c41a88950cee20741ae8a708cef082433b8429062e3a440e481d9069203bc4e5892694db29b453c439180260e4254fc87f153e14d42de821d07a62222559c5bf1d492abe1ae885e95532e1440e4a9f8b3616643f78a73114d2a761e981f894f307e444447038e06008a539c78f06b20d8441a8a7190be29be376871307420e7c4c3c477130d29b65a284a11111298e0bb822a94c3231c52cc3b10005295e36284e714ab01240fc4a49870a0c441b54a418b8e16c251ec5bd043128ee3e587d9145b0d5c3e343b78c4a183a0cec20904a1061e276819c818316345a7402f818200bc1db81869457039424b41a1802228a209ac179026900e60d0827f007128a600f83de944f0cec69d49e19b1a16b46d042c3867e278206fc0df00e106b60d682c3041d286e06e82bf060d057e4a5817102a503de07b815e942f07a404d8a15862e011c0f949ed8b6e27b24f5c53513d5284e2dd829e942303bc09943ef87de130a507c20b03cd282e0ed8a09968639924b3c53b07ea15ea349c1111d210e2e31e869286cb171c4b386c2833f0cec0cf838b06c928163138e64940309241cf49fd862e0d124fdc209068527d670681f893e71eec3be49ed85f2169430249eb8b3609324f4c1db0851240e725890293cb012c4b649e3834a083a4f0c33d1b35277e2008df093b716ec179860493a316fc3b881fe92ff10bc2dc897f144917362cf85cc88fb023c23e49cf8ce21ac22d9c5bd0b651c462df8710939b03bc47148d38ce6234a4e3ce6700051ab601086ac833f0cec0cf49278cbe1e641a482e3124d271617882e1017526fe2df86f49377074c73245db8caa176c11849ad80920f724d3c31d03e5263e0e9813c931b08c411283a1073e261e16086ae8d4f1a9c3754773854a0a8c170827a886b20641af87ea87af02ac05685dc850b02d405b85dc803716dc00d85a5050a076c364428580360a1421a877307ae25e21ffc4211a0a0ffc68e43d78a6a0f5a4c0ce3d04b10f5e2db801b0b4a268414283d7086a0f3c011879b0e9e1ee44acc65d124b0824491c12b06911c0e3a787028c370fdc2ea8a9c8b9b0b9c2eb860887af16dc1eb8924886b16942db863905f2186c33c860b043a10d400142858b6e006c2d28639050a075c2e642858c7216dc14247b98cba08240cb47738e4e1dca3cac53707a20872351c1931e350e5e1cb8dc5073635aa142c2850d451cae2db83d912491c963188623068d14360c9815888770dfc41443998b4a16dc54f8535041200f40ee8398807b19742bd401b887616dc00d850d03c204f4732831b00791c4629c81cf04991c162eb827a82df05bc0a4411b8092046a34ec32302911a6e25383c085c7197c5d942179b16347410b8daa807b0a8c15282e304f5006e01e85b7003625e454f859707a20f64263811103e61e54313872a8a1b00f4263c50d00ab248c5ca84c6803700f421d801b00aa229c34d8361087600f400d80550fdd1a6e01e843b00360154563401b8b6e2a7c4bc804b0b2e006c0d481e70cba1c1203ac1e50f2901562db86390cf218b402a8bad03e6399408381d1000625fc03a896d08991a4e18b86928bf709842fd468d84c20a1a03ac42f00ea1ee219bc3d1094607d2142c71108610a0e32d833685030a046d78d2d05063622140c28104fe0a1469542819a4a0a046c1451d87060dfc4c7436d86fe0db217fcdf30cfa37da150c579031604ea139c2bd04ed09960c58b8084c719e47ef815480eb02e403a415f82ea04c2040c0b51fdd01d605682fe807b15741c9843b0b6e177c31c803d0dea19e403a827d05e6260415081e3039e000c785827b190a295c03784231cce28ac4ac8f43054e04a40a480c90142000428e846100ee3e0c0af869c80eb18e42db86790c561bd41d0818f031201c4052869b00ea000c3dc895907a610cc0fa81110e2101d603a85b705d209cc00180a108461a3413182650e4a0004227846f01ce180c029815f018a154c7ff80cd1ec200cc040469b8c5216cc4c18002807b10ec2db8639130e1bd433c803d03c20bcc15080031456295c34d403d8742062427c898d007a032405288030502030c4d1c1a704f12636310862b013a0bf4174800301d6399c1318b8b08de135a0d4c63103522efa4c4c17501ee04ba4c3c43b0b6e18e44c086f50cf218a40ff8985031e01c405280af10060a1414180c901860ba413b498580aa05540ac88d301e20124001896d8762008a413c96d104d)) (q (ReplayFast.packedGroup 6 0xf2e31d80f3096210721d4c539034a093219acfcf053d0b6e45d8b4b0e962d4215bc2db0d19030606085d30dba2c2c2ca897681830adc58980c112f90ade15b86dd0b0e2582198c3e107ba16f42e7423d847a3eb20b5c03307f60ea419a843f0795049e0b584c5024e0cc24ecc2cd05aa27624abc64314d11c0e70681f485c70b8c3814921862e0d1a1c5c3bd0715147e118851e918725f449082d112ad05ce29781730a51226e2588e448b4f169c39a46d789ca226a25ac86506ba208a1bdc1d303e10cce461834480ff0ccc25a807e83ab07541bd88ea84d70cfc36b41059bf236dc2d68dec810305c41d0808081d303a4082826a9563039424c49cb968a21da46ac48b0c16112406b88d492a318cc25184a5145e140246ec6270c6215da46ac4491e7211123d2c7491395001e0eb82ef173e117c00382a489b7143c26d41018256040235ec7a510a5146e2c5859515610abe4a88589129907561bd82ae838f071c0ea802286f70dec47b838511a902fe05f86bc86ff3894250851a86f70dfc1bd88dc81bf3efc38e80df08992e56245860a96c7090c7e7829c96ab22bc4cecb55103d26464c8899c81b7036c2014b5586ba2182570c6270c3e18b43198af6836718c4313862d0c6606cc7e78b8d0aed03f607e814694d319143208a6895bf0d445e9445f8b6e2d8a198c45f066110162028ae0930b18ec56f44538ce6261200cc53f00310cce22983329437196c5aa42418482286a509c2f31425259e32d896696e305445ca4a578942295a0bac1751d79282e2d38a0a94e7188431489c70af5001e06c80068f330c8c3cc49338c9e24ca378c63d0de101f632f807c829f053c4484479888211e20a5c353029515961908b7087730ebc1dc81f4883b011c746440f857e1aba201c40f14e6102c20183fd1a05103e2b2841d082e103c685441d9bce107467f45658aca37a25fcc4ed0a512fde08781090f212fd65f280b297e714d43948575058e2faa5f8c20b036d2fbe276821e94331c8c18f8a1897db170474a4beb88ee17725f4c5350b652f9e59f83de97cb170437a4399873225e25f1c63b07cd2f7e2518b3f14cd15962b28dfa8d8f166439a45438a861b1c5ef44dd8cb613725e8c65906892e6e2598bd08a572e6c295419b81c2066a5f0c4dd01de047a5efc30f0659132e339831f09961c8a5edc9b71cc92f56276866e8d3f1a7c3764929862e24a25c7c69f04492e0e188875e8dff070439f86ff171e150a117c22f17052f4e1aa8812899f133c07b479f8b160d6441b45f38be619e2288c6550a221764114469f87420e7c4c3823088df11bc34f405b80b61e7a5e8c04914a60f82018c82d06aa215a013c027006200cc6604bcd877605fa5e2c013003a045a5dfc10d020e1e425dec049076903562d08734812f035404b4ba5864e2e925d9c5c717b1257632a82248d73011c02181568b6303d44ae436b8b621ae41b547bd862e0e2c3de4b998a4a078459146ab83c21aaa553c041154d2e5606a8b938082024a5c4c63d0ef6231c31a422f844608ba5c1c22f044208546654b418a8e16245a04b81804209e25bfc01d002207aa5a4c10d16912de625084a30f712dce2dd82f30c152db61098631048d2dae1ea81f4942b28542144b69862e39942f181df0256008a5aac53b07ea15d25a9c5c105492d3e31e831708523a441cf83a1068a011c3594b4983be17da5a3c77f16c12d0e2898224967f007c00a81148d3b0c7c34e46df8c721b7a596cd1b1a3e19f467e456594e6104c68644cb8c6e194c39a8e8f16d60d1c2b284cb01ed2c0e02c8b029657128454e4b29863a041c2fc4b238b7e07fa524c26114912c7e27b821e8a8f16242a34b0f83be044c12349eb8046383453346178b82185a2f2c6310c460d1221dc5bf03ae27aa1c1c43b0bca0e0c1c288409607069434a4aff81ba01c219ac45307f60cd257cc0e515f12bee32c834695f30b047ce433387f60cca57bc1b304f52a9605b80a90931049e72b8126866313141984a75802a058207dc0f901f51a561c3869482f305e40984373867e0dca2e8c5d109c129ce5398d05080e37ba539c3fb08023452518ce651d2226d60238116934b16ec1778a72933b29d4572837b154926464c88a43070a2a0a4c8c38306fe28c228ec51d132226741c289b48a3b14744cd837b1349179621d85e510d110ee21d883e95eb0d5c53a44db825a197c26d4af1910a2ba640b835d10b12b9e01f8eec845f08bc6bf8239197508be116822f19b910ee21d882a95c3101c1fd8d0695bf12844a140d181a200e256dc8c70cf12b66001856c95af0bbc0f747af8c4e18c42ba47758cba2b5a390c20904ad10362c0840d0ee91a5e31387ae86831a5c6504163999e16b466f412382c603b426283410e4239540914ad7841215ec31883448ab716f42ad4ad58b7a0872566c5bb07191dc61e987710b652b165a086ee9573113422483c3084619aa55bc2a3153f035c0494a798a72073c2d949bf8c7226fa539c1d3053d29c67df81589397108c2d749278fce22562c487f08e2f0d7c3f746cb86be1fc221cc43901b2119424b4677832614aa21fcee30e2d001e21f80068abf175c30242f58abe22a20c5c5ab03150a1e5ea8682835f083c0d78e64837b06f43614185830a229c31b8286830b0bd440e8b85030a19dc30f8e5c8cef) (q (ReplayFast.packedGroup 6 0x1c860968661055e25e429a801b0b020f3c3dc87ef0b2a1f32096c661025a0aba0d4c9791742012c29a865d0b6e160409681a90f2a065c1058b5909af3f7453041a989ae25e45d0804b0cba16dc31c858107320f742e58e6b09de2e2c1d78729047a03ac16b87bd11da06a226bc979174214d432e858107a60f3c2778b8b032e08f407586b0825b25e45d0804b0a6a19742db86390b022d1c390812d0f2a128453087a0825b19741ee85cb09f2259c50d83f5025a135a390c5810cba14d45a3897914c225e45d0804b079e1d3c31c85350b02197416b86911606134c1a4458b8cb22d0a2c1c021002a07aa07bc0f70685125624a837d15290abe39085830cba0abc476858b18370c5c2148a17068930660c483a0968f17541fb857493e3300c31a455f8b02301c2af80ba903f0c7c40f458b8d9616242c587e6903f1c8c34589f1168d1b2e365881e97ff00ec0fa4b598c76300c3d046ad802a1ab251cc1131471249e18f8bfe855f1c841578361124d15be317856f09c129562dc8b588c13042c3c844dd94ae1822096c57309ba04b47cb451b94aa087a157c51b055d305e430858910ad18261ef842c830318240c0825289a718bc269803c980310740fa49dd80962772390c5830e42300460ac20913fb19744fe47218b020be40ce8721182700d478d4c018cc22e5c2c4899c90e3026c1a2458390e2160c2c488748e27141c3a344778dda11dc389487190e222b251cc10b004521c62c788708e170a543854943928628e41ac894c92870d5c1b0893684b7300412d48798bea0c6473281c903b218f433985b10566287c5df810b18150ace2d8894284b72f0443a88ff027a06e4438887910e614cc361873d0566130c12d8a409823129c50f4c0f832a303617b83a497731d9c3a48bb91765302e18c8e6503b208ac2fa80f1022d034606885e8960b254410f48ff829a23fc0a68b050aba25f25cac5b9172914ae250852a97df139c216452b8d8a139c295414d829a2fbc4be4b018a0e2c025fcc1111815293e047815485970984165414d90ee2f040a687cc908709845d9414d90e22fe4527886d0222210c60684e3043e07f40a685150c56110c2b64c0d8c8a19943b3870910f21a9e1c286a709fa3eca43cc11d10f1302e514821e949f25f42ae8a4e93ef27dc5264c0190e22fe62c18874899f1bb47478c01099e1eb25f7cb6716f52f160258c02896f13fc25b4b7b905a0d643f349f98caa1e4431a46e181f60d0a08ec11d0f99195e05582c71c7a094a28ac21f094a05ba08ec11d0742195408e86e10cae14544c646e1823a157437046578cae0892437cb43029105be0b78156829b087c0fe84a509460f7c0a6804502dd1b861128b7b04611b762898084823b21bc36e811c87d30f34011411d823a21b44978b96823b215c08e8bc507d20d6c06a87e687d30fa437089f8978b0fa41a7c815069e20b2370c11d0dbb21b434cc4ed1c6d0fa608e886d0c7619c433c886f022213b45f785d303fa128c02583df087a110c5fc86e102ad053636e83de823b2e5c436811107d204740f9814d02ef05dc34c43e9978a2e5a128c25507d20942604c25504a200fc1f44bc5823a21b4088894f1d2207cc0f8804b0c66189c02d821f14e329c427084f682bf03dc0af4b798096118a538c98902bd28a6088893c823b04745cb41538c5e2de209cc13914e10476436863b0ce2044433c811d0a2624f410f81f50a4605640a98443008a28a40a4411d90da044408e822487972f14123405780ae0f2a381c0570e050b8e02b82e2883b015c20e495180ae2542207c057081d071e02b81c697ef015c5fb42fb80ae0bea355c0570d552e6602b8b9896d3015c5b445b180ae16c2284c0570a111e4602b8790943f015c50f4bbf80ae2efa5c4c05717111ef602b87bc8d2b015c34a49e580ae279257cc05715f127ae02b89ea8f43015c3d0452580ae14924fac05713e9271602b89c487df015c1f7498780ae261a4b6c05712d924d602b893480eb015c03a492980ae24a2334c0570cd11dee02b877a91fb015c47e474f80ae1d3a042c057010928be02b8a2e8ab7015c2ad46ad80ae1ab2357c0570d5d064602b8190980f015c73d4c0580ae387a30ec0570c3902ee02b80ba8047015c0114c0380ae3832600c3190c9a0d1a5ffc72301ee0d1a5fec08d0545257e02b895e97f72f9400c4bd3827615fa5e7c5c11cb9256e1ac895a978320545d4c35310592e7e3388792971f18dc70a42b7856e1b0a34fc0570d3d1d162e0808f05450ade15b874493ef0d4c4fb4b5380ae2e3a537c05714dd2d2e0e982eb03e2096479683a4961700745e7498d80ae2632260c057098105be0b7815894d30f340fc46f780ae043437b4a27803a09bc0b749df81c20af4183497d90ae21dc1ab882c81f703ec098497783320e823c7c55107191e0e2008da484d709ac5138d3c80af1e0c3c7855d00ad22ee14c81588f1704443c585008ba704442e985008f2716e42b6478d880235c23c5c63303e91cce08881fc8e4f023c5a940598b7e0e3202bc05900ae0d0c393878d0f260d5c3c547278e4e1b342d087328ec3086c65f474b8b7615b236ec049175110162028d1713be37f2346cd8f0442339a2bdc6310c4e18b4319857b17821eba2e9c633043d10163b084051a1d12c607f8b9c887f37946f185ad1b61) (ReplayFast.packedGroup 6 0x7f40da851490eb20fc1ab886890db1f7c0ec81c90f7116c6253811e848f208c123810d0b622f82411c633063a047a3efce6503e204343bd47b98ef61bdc0f9479f86ae235a3cac5af15d51cae1ab88308de3198451d4613958e0d5c52d4605935629fc5248aca8b1329f45248abe892b0c6424a813c879739940f98b7f1369093618d83ca839718e42db8e5d003503ee05c817e80af093402b80070cc203ec12d85890395165608883370ba6087c2528c048b13136c5bd40fb849a03ec4bc83d91742072c0e885810b6e1e543cc40fb80ae03ec37841cb80ae072a101c203107509de6048ba284070d5c43241b7840606dc70e872b04ed157e29a8538881b0d5c560405780ae103412685950b12157c26dc4db0bc23a742c7c3d1063628e22c4c58f00ae001c41d83531045103602b82ae87cb10343098cff0822342a02bc24d0b12015c1f245cb8fca0d5c3f040578b0216dc3ca8979000e2e8402b86050baa172a39dc7e106a61f7a02bc5b712f216043ca8ba10a6a196c3628b4714c2015a1f2c589049a25e41ec85810b6e1e545d0879f07ca001c33643e587ca1624126897907b216042db879517421cec3cfc1d10f331dec3c0ca3903e51cee330825f00361cea1f2c589049a16042ca800707c9125625e818287cb14d429c87e105f20f944f6846b09291cee1a988d08c0f26bc5718a491505162607d85890c0d0936436824d0b1e223a378c0070cc225f2126c24d17421bc40038661147e076c4a1859512751cae05c82648c0b18143d486f88de309345d080070de229344fb81db12b51be630187810af11bc6476824d0b6e18e437a824d12f21604003825f1742165437882f903b6198400d8909172a29441a989fe8de3268c37c896b123a251c13080c30d6109c605a8270849b001c330824d04b60abe2c482ae8dc32bd4572469f86ae2182126c24d0c0e03ee5b380fa849b093400386610b120534339879315e509667df82588c0f001c41b8357182d152e05582070d090abe2c788ac849b16240e5c007178103ee003879f112a2dea01fc5d507ee15e2003c2af0a6a001c32c86710c7200fc2a58661049a181c0e581dd1806079c73684f70b1603ec4fd4691879e2b522a5c24d055e27a41578535000e19642a5858b0ce218e401f80fb13f609322a5c007055e097c12685810cb2082439486070a6a19c431c87990cc60ebc56a869f0d220d742a54691955a163c5994607800e093415785810cb2082401f839917450cc60798116849b001c1988a6f049a0d842af43998a6a1ca41d78196849b1b842c7824c8663001c4e782ae807f0abc00386710cb200fc25086390b0214d42b286910de20e6201fc2af0662001c33886390b0214d41048691007d0cc619880070ce20abc31c853504be1a44303872108510cc619480070cb219c415786390b0214d43488331094215941ccc1e717460e64395820912cd079e1e881e68e5714d42c08ba3043a2acc1cc453987a62b52198c2af0c72001c33885350d22160429c8209007f259c3318ba3066200fc12a46e1849a16544aa46578c7216f472e4539800e097c1ae835f14de14e226dc1db09b516461828980800f195c2c88007055e18e42c0865d0a6a08242818a73050a1b82355c2eb1ea9195e15780070b22197c31c85810a6a0824281872912ce29cc1fb86910cc6195c2ee466383ba072c011465785822e8c4ee86568b23001c33185910abd198e3fa859510e9157e5c887e68a7309342c7895489b716041098b6d079314dc29c8a38875302d40548302873318e42c0821d0cea3002126c94d0b222ad20f3c53507b22d62096ca471031001e15785b70cc216040038795049a079c3888399025a2dcc30582ef098d0e6651c86aa825b0abc09680070b6e18e42c0879509122b6a0f3c007055e0e640f385810b6e180c2db824d0b02268460187950baa136a0f3c581055e16dc0038795160604b41578399000e198426385810b6e180c30582fd03cd093600883d907921ee20f3c5b70b021e5432e8979174214d42ea855f009609340f383a9032d0e66157812d000e12241cc85b70b021e5439589a11806136a2e5c8c71d29081610280ba89b718e429a88c70f410e6609682af0732001a1e4c5810f2a18e410e862f0c52188c6004399891212442db85810f2a19744bc8ba10a6a012c1e480bb049a065c1058c031712079a126c4a109ce136a003c661055e006c2db8581049a001c157812d0cc2006c12685810cba25e429a820907320f3c2e58196849b0abc0968581049a175c15785b70b0214d433182af00061b7a2ebca550c7225e42ea83cf118e0f9a126c661055e006c096863912f22e84025824d003e0ecc1d88ea500061ef2126cba10a6a16dc2c0824d14aa2e5446a85d51eb225fa2e5cba10b0216dc2e5860b1eb2197c29a8b47049a289446a45cb8b0214d41e4865f168e16dc24584910b96093405d83f500f915de1b087c0879319742eb820d0aed09362db873b07920932581c4291d22042c60247b98b02086412683d90a491c767d6871d04311c86602853712511be6751809d07c906a631c86f8825b198415785b70b0219744bc8ba10a6a012c09684f7168a06a43ca8197041608f40758b58835304b433082af0b6e25e45d08721168a13dc0d4804b0c7216041cc85cb1cd601bc07587bd098d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b841738a3714ee1afc4cd42e780ae04fc4ab86650ece1c2420a42d38cc2053c169413f8cc204fa0b8c59f0cb621ec24585b914aa2e542e685d505f6143c5af850902e223542198e67094e1382169c60514a104de01c81370ce61e4c49788d70ce61e4c1ab885883ab139442e41398c7a12843628a570216287a09bc0db0072167c31e80570cc20b4c12f8957029a26bc33287670e7e1c240ea8111145207d41e18139013e0f9c5d5813705ce20dc562854114ee28cc522861106d90b9e1e1805712ae19943b3870905ce0d5c7d98607158a2a12173c05712ae1b8456288b483ab015c12f8957135e19943b387490b3e0b9c46b85b914aa23542e284230622075475343118dc216bc53b42e780ae255c4d786650ece1d2438482e70b72295446a85c508460d5c1888ea70c0e0e142d78a8486231e5437042e780ae255c4d786650ece1c241ab88f70b1226a2169c63d0cb6128436284e717c2399c1fa800307ce137206dc0db0c2509c624a82e70a95036e06d866104e2260206dc0db0ce617d206dc0570072167c12f8661029a036c16984a10cb6260408881f5078612ec43681f303720ee45338a1b061629c45d585c50a0a04dc3c2860d0dc10b7629e878085a7128432d8c8d0b9207e428d810b0b622f8206dc4a10cb6138c2e481f90a360e0c0858be118be16c201ccc1501b600e444740db86220dc401c80db0df6015c16e86650ece1c24169811106d50b4e25281f303e218b418e856d05a628ba1b8c0390bee22921b5c8e9122e236c4648a4912310b7633086d702990b4e53385c285a31e444f84271822228a458f41778a762a4201ccc150071050e1fa857e807305dc330825b08860b4401c831905a60dac16e855d1cca07cc605822b04e2050a16ec05712ae19941b8876705ba0fa45228bcb13310fa63b686a10b8e2ee45218753132d0dc64ab889500ae19943b28e0f177222aa1b5c66104b60b4c18886450aba302a188c3191cca07cc11582710222050e085814285a70c6433084e3029e139443e84a51cca07cc0fc851b0392042c1f440398cc2096c108805705a60c4444980390aba27cc485403980ae0b4c01c883900ae0b4c01c893e8623015c4ab82d30cca1d9c384821106220dac2ae89f311ce236402b86a686d7015c01c889510710c464ab82d3116a015c33287670e921c244588ac506560f0c0dc894f1cca0c2c475837111950b4e272889f109220cc402889711320c441c282610b8e14cc1b542d182ee19842218b4509ee0b440598c0b0886198412d8177168a13dc168831900ae255c33287670e7e129473281f303f206e40e483c31472151c1e68b2085a3015c4ab86650ece1d2410882d111260b4c1c9851d14be29743be8bb3065609fc4c9451d80ae2cc4068888a85a3084416882d30726129410f81110f690b4e02b803910720d5c56e42d1894a07e428d821f02162c9c1e6891c80731bac3b387490c82246c2e3877d132214745ec82d306560b44130803882ef05dc22185f710f21aea322ca6500ae1914332876705ba25ac568460580ae191433287670e12181235dc80311162234418884711260984322838517b917de32d84e709421b1452b81f902162f841fb8a610b6318f402d8a1e82ef196c330817709f216c4484817790f2128432d85f70222253c43681f314ce0fd45d5898902ee1382306c9bd15462d0430686bb0df917de22185f7042226041c987b580ae243447288a112261bac0688767117e1d24421446f9cce11bc27045f780ae138c53688351146228445483c30cd613ec5d245f58632261429d853d0be9110e06d83170caa3f2a06dc0db03b319545a940db8bee110c46f8511063219543da895b017619c431e8bcd023a198472e85c311fa036c47787c702220644043815881b713d40ec80db0a5d23be22188df11de25745fc48ef86ae1f2a46fc0b3130112de3198a671341127643683cd129d110e2fb811d135e110c25b88308887061431e849d0f8e04444a8844317f112762fb818500ae04744d7849d12ba23d432286650ece0d5c479853311de237c4dac49f1705257631e811112a2110e4ae8e5d03ea148c2e1844302b1127602b8bf9093a23d61ab88f4893b1914332876706ae23cc2998ac5078607e424e8b8311bd26be272883306ae21724d5c111160917de32a8b5313550ed651c8a2f03e1076618c863d076a2ef40ec85f6935726ac21286128b6321b400f83f50b6126ae250863d135604440fa886d0ce20f345e349ab884a26024d0c31b14722dac3bd4981945a23c24bfcdc1051a36aa44ac35710c518161ab8604896f015c32286650ece1d243848b6f108e225449f831106e3098425b837092fb270459882611531034632286650eda1a843b38749065614cc48d85c70efa29041c280d08dc7171c371496b979627224adca6312b91cae2f48e010b5a36f209fc72b027d182632a8671094a18f473281f30c6a076430444a58c66129425184c092ab190c3228832928f128c51c40b1832602c428644b18cea18d407984b0915722ac4308ba71161105659d8a9b15a210544e44943928620ea184c2950611250e1ac87f4927711a42358236923b1dec26046058c0a2b42456c46b0bb90cd6319862703622372129c33504a515ee30f857a912b297459c89c3082a2b223cfc79f157917d651c85f48a2b) (ReplayFast.packedGroup 6 0x368a2a0c7831b4d101667583fb19d9058e0b18cd88577337c15d8cd2801b336c659800d19c50f961f284048a7b149c1d0451399c234242d68d008587144c29e83fb058632a229ec26d067a33da29bc5c30ad901361b382ad0d52013405f80cb1a621004697451d992e32640cf8c9a8a2723046598cdb001b003467d450f882610046b045098092012c0f845058c5a0e3226dcd191a2216b467144cd9a26339c2d68d2089832c4c08e8b0d0b862c5c22385c70f4a1b8a239c4210eb50eb6294806108e60eb222dc0e508b512de2e18a81088d129607380cd07f6033a1bbc3771c7a044c0f8449b8b8e126a24aceb1181a0242246c4b306e30f341b84479894a07e410f83cd021609fc260446b9f2a3eb40f8444181721102221c3d7050a25da220c0ad1cb6185220ac7a904d2399438781f0802f0e843ce839f01c2005a16ec6310a760b72101ce91040619740794135826a0892149c2930ad9103649d83e99562279c1d243e788e6146216dce6503e6011c71c414d96222d4416d859307ce05344bd43e78b26136c4bd42a380be0a8c2d543e39cb6279a151c61909660a8a1e4c61903c204fe09f81f0866f14943a786f281b31dc41e985bd066e24ac021870314f2024405680d9086639c21dcc73f0e921bbc5d785ae864b122c1928b5a876b3ac4048848d0a5d0a8e0f082a30bf20cdc1ec877a86f716f42be8a3c86e309fc0f9436d90d6139443e436b8fa613943e64357896e07ca0c0c18105a30b44220882a85a3060416843118a6a261210cc57d04310bee27c811e85df1c9c4ef874485db253c1e8807485a3198423c82d085cf043c084852485bf06b426142d38e9a25b430b42d186b21f92152c5b307921dc2151c6e717322c8c3188b0e84ff18cc4d0425b8cc2096a138c6230add06ce30f81b284b309042ad425389162882123c3b31135091618b8afa848314dc34842298946299a103c63d0f79080e18b8a30833f08540cf407580ea1f7a0c0c0390cd905362cd853503b62ed42f0813f80920faa049ca11134e04ca02fc37b0226263c175805f0482024c7e7813e81a3166c5d140398072074c09e80390ab2074c21d8661029a167c12d80d106f60bac101805f03a60dec17582030876024c1ed83eb1eaa13e40c04203808200ec5b1824e81270bac1bd81d30976044c1208b631dce024a068c03901a2080c10341438cb618c40a1877a840f17040e9837b13760c6c11483eb011a0a9410382a284531d14393820785be09ea02fc1d300be3f3c1204203807203442e089bb0c5a3a52068c203007210ec06883db1376156418e86310c4e18cc378886d07ea29ac1e0420384060344330814d09ea00e421d83db1376189c2cf855904b6081c3788181937618c4319837b03a621b408681810481081e16f822884070344330814d09ea053c01c843b07b626ec318863306f6167c2ac825b03a6015c378886d021a060412082c9040621d43be88808303167c5b1856b048a0f0421c840281a300e44dd837b0ab2074c25d811301a2081c18e86270c5a18cc0fc85b11045034601c837b022626ec313843b029a167c2ac80d10302090416482310b8a198412d89af00ae255410186a50cc906062b4823081a300e42ac837b0226074c25d843b029a19842cf825b01a2090416489af030109064dd81d3049e3efc71e86d901562b82068c0390ab20dec0e984bb087605342cf821116c62dc455380d109c614bc5a240d180ae235c20683570d3e218c0688868846f18c431386330782275c2bf4229830a089428886dd0de105c61c3804907c505360a6803903a618f40b8837b137606cc1148745002a0faa114c5c10c7a06cc5fe877a82e321ec0a6c039169600e40e981710c7a05342e087ab137505c62dd82ef04a63efc152414d8072074c0a6878b02e2156431e89bb0c6606cc09f82c903f2138c0c0420789ce1e7a0c0c05711ae0d5c47b88650efa22520a6c03903a610ec1c8814d134a0bbc7e787050301053601c843b072205c42ac8661029a074c373863d06f626ec60483b50966189c31881b3075e04fc49887af048211ac03041718072156421d8661029a074c31e80570caa097c0b8837b1376044c31981b304a204fc176824103f2081c24984f7080a15cc2668228840f144424b84050ae608dc28986da836f195433882d082e300e421d86550ce21564330814d0c7a04dc0d9843b0ce2195409b839104be074c373837b18120ed425983af0f5e176409f82ed0482125c030413f83a6096436c41378c7a2c3c5e440db8bb2263201cc03903b604f406d80390b36076c2e785bd0cea2e8429a8bb50c7a04fc2f08e9d140a03cc024813700b630241e88a2317e6081c1f588ad1d8a2c6209fc0db0072166c0ed85cf0b7a2e8429a8bb5140a07c40248c09027e081c4d683af14460f5c2c8413f8072166c0ed8535176a1b9c1e883d9026f1dec0db802281b7076432a80390b36076c2e789e90b7a2e8429a8bb50c7a015c3308e9d027a07c418d831d0366012406d8117135a0ebc51185c5026e053c27a8dc11b16255410186650eda1a842f5827f100104de123842509f1036e37383d107b2008a01ccc1500722d9c01c80db0b3e09c206dc1370072036c2cf805702e2097c169848b14aa173409f85c50baa0b9c3c285050a121bc2173c05712ae04fc33287670e92)) (q (ReplayFast.packedGroup 6 0x18b4319813d0c7a1dcc117829f15ee17641ce422f9cca0c6c0f881130f3218c431688ed0852017c1708269153e0fcc2d98b8f0b55085e09d83e4841f04744e585910a2e3812048c0250122083c47681df039a1e6431e83b1180607e427681e100be0a8c060809f0cf20a5c1cf420f812200940e681df0f320ec41cf82f31eb207340ef8c0303ea0bc41708297039a077c16e813b03c2017c31e810b065e28e40db89d70ed2124c1078e330aea15e432e87a8841f108c27b838d000203340738bb707f616440924091873e0784012805f05e60a5c04886cd0182027c2b641fb968a229a05fc93d03f5024601282f3052e078402f85ab01a60e32026c367055a1aa4146804d017e02420ecc25b10ed025e5468269073d0246016833f1a45009601281d90122025c78d81619e5a07c204bc46b012300945b381d9027a0e7c01281d9085209341d18a0902c2085c04b80910b6e1b2204bc279029e13d4134820f0bb22e5404b82811189085e5098b8d13b505860ec813d004a07641d18a09029e13d4117409183b20e8c5048429004a0bf40a784f511fe085c18c806101220f6c1d785b902c21be2048c0610276258c2dc84470c0629d404843c99bea37bc20f8d04863303ac1e44217842e163402b88ae845f093426f827908520c645048393065216c411785cd00ae1fda1d1c1d907462f6c0a7802501eb0e7c07580f48747103401286cf07c50c6613483a283b300940ec8c131f5907660128b6707d60e84206844f0cde009425681d90b6e0f2c18c831b062e07ac47f801502fe01820ecc4ad0b620e841f5840d089e19bc0a780eb004a18f45b2860b0c0612f426184db03ca1acc1a181d90a0a0184416450582c20ebc4bc44db87960c6c18b81eb11fe00540b08060895b009425685ff073d12b61f5840d089e19bc26d444f804a13d40e186210c4e2d9c25683ca881b23b4012417f82fe3a6472d43eb873e009417c82f30bfa0f8c26d85a31d0e189c1e543e389ea168c28283ca87bb122c2ff86791762034a1e4c63d07d90d8e069856c851b08841468363055a1aa405f8d27082634a2125c5530075080e4f0833d0daa16b469f41d983b20cfc19d8d5683b31a1c6cf413f9b2610046ca40f58bfa15b2071c62d159902662a0844e804b0094485403b95560f82017c7a9073d009631e80250cc2015c27a814f005e02642d880e31cca07c431686270c6200ec19840e384220e4c194823d049607240e98c0b04f2173204cc46b005f009401c802e80930f7424983af00c100be0ec8049005e04fc5d1402f83b20094330814f09ea03ac2aa81d903c207940128661029e015c27a804901d60e4c07a872f013234cc5bd8df51a3a0ffc2098e0304ba119c00f8497022e038c69a802f1ae903d6012866109ea053c0758e91062e045c07a82d683b307641e48049004a198427a814f01d6080c214825b07c60f6c2b6843d07590f8e02480250cc2053c27a8057040610a412d8d1d1bea0ffc2098e0304ba007c00a872c87930094330814f00ae13d402483c9023a0fac09f8661029e13d468e8df507fe104c70183e308ce2ac41d143eb823a18f41f5804b07b60f840108bcf03d50fae68e8df50826103470143c9804a19840a7805709ea0124101842904b604fc1e443e7803e005408b43c99a3a37d41ff84131c062a941f382f51c090dee209825d1c05080e0dc802500ae0dec101802486f719840a789570656222a101c661029e13d42d880eb0e4a080a024c025007200942ea86610a6a13d40a780eb0792080c28e8e6503e20fac1bd8627002a01242d781730a5e0654294851f073d16be2b983a50b5e2dea2b9c5730741176605585d88a3b00942ea85510cc214722ecc0b5033115562aa856c8bab198401c85aa8b9b358c6d5833f12fd0fce31388dd0d2e036c1f985dc84cb02e416082648b8b00d435b45b181260c5c16d453b8a7615e44eb83c087af07ac1818021035602b40cb82650caa0f5a012c025112116be72d83e302fe100a28fc987060602e428f457381c2066405a830286f707c41f583c900920dec22d839e8adf0eec7288bcc890308cc240451d89ea136e0a7891e840718f4101423989ea053c07540258f6611ac01286cc844708e4266822302c508e611c82210d1a36b42d68da8858708cc11682211af1059e29383a48247331466685ad197901466618cc707f63302012c57317b60e4c732831b03e204f421487b3065213c404983eb004a012402080510ad2159c5c683a1073e005c2938523169a0b044eb88f9088e059c091844f042a0b0c49c444f8ade336a0b3c547009901461c981f107d601040248025002a10a40498bdb09e2399418d86310c4e04f43d9832907420e7c07085270a462d3413481670afe24cc09d80b9089e2b84181827d0b5e111c0b184db0a3a0144062896306ea085415c8ccc8b5f07c41f580490082111c2148e6506360e7c134859312c5048e64e8cb1198633140918cc88b2708b41108d811aee16b46be459196022c1a2b9c39f0c9e3a1c3d9857305820e8400b80e113ae0fe40698589852e15b22b9cf590c9e3a1c27885990742038429385730ada0a5c18183cb0b860afc318832f16f22f4c22345738c9e18a4316800305b604ec49087a9151915be66a83fb19ad156e51280028a9718841c64547844215062a08413080e) (q (ReplayFast.packedGroup 6 0x9c732800d0b1e18b42b6811306361e641e685c3075e18c431380330af617c42bf400d80023994316856d0c4e013c0068255049e17f41728017006e11c44c689d6806f0004732804f002e04ec31886270afd005e00b800d009e000412780251cca18b42b682550bfa009c0f881130b3612da006c39f00023994316856d085218f400682e90be617f419a400d800239943138b53004e00340008429004a399431981f90a7a13b4318862d03e20e8422a8037042602f201bc00d00020094732863303f213b42d582a5120a009c0068001085204f41d08195060602e40128e650c6607e427685ab054a10bc29f858105820a9c02782c909c60c6c13c8093065200dc05f87f2806f014409185130682058c01b8215067e0712028c593120e1df43fc404f804a00340008e650c6607e4276862d0ada07c40898631027a10a4013801700660e7c17c82430426024447f4033882a0e7a00bc025001a000473286330a7a07e2000c01716ce009c00b8025001a0004025803302b6012c5698463076a036a019c4b3009e20240f94001801a01440178017004a18f400081f90c4a18ac31784a31d2a065c2f883ab0afe05fc2974001802e0034013802512820144049863d09da00045bd887680030134000839e80130cfc136850f01e9000601980090b061ac406680e702fa0fec000400984a610c417484bd005e13b412980d31d2a17cc2fe80c50fe61f8400489650406015c19d843e80a3005c012800d004e3a44085804d00a212cc06d805f16ce2b4a06dc5b90649014600b8979002e2d9c013805c80670f740b34017804a00cc025815b004e005c012800d0066012c02880db039211e43cc85c307622b6206dc04b00a218f40178ad303d606ac7198bd50182027c2b6843d075a096c4b080db0469005e01980251d22042c00b805f87a2301200bcc15004a009c00680330096014474780171d22042c18b8ad3142e030404f856d087a05cc1a54051896607cc316877b091a15b41e885c280670094013803303f2128c312862f1d0e18ac2b6805100be00bc0cb405f8aa216ac23c85c280a307e4312862b169d00ce012805f03922504089879903b6014401984af065e009c30480ed04ae0b9429d813b096e0d8a076c23b073d017e028802500be00cc0068941095e13b42718027009a0cbc01780bd03a2009c07e8025017a2504089863d0a6a087433a86350caa03b40828571028e0efc4eb414787821e62082c2a1036503b631e8027017a14d410e86750c6a18fc1f2813b08ae03b402b814d04461fda07ec27504f202ac05a80b907dd03b606287f30fee041426686651286104c3b686a10e55031611180bf90720d6445940bd8182027c2b685c3088e04ec1f2825b09822c42053c8b70b0a22ba02fc033004a25042578027065e017c03bc53505ae19d410e405f982a017650b89fc80a314f40064033804a003427680271282013408581130c7a14f4028809300be07442a8802f0dea15b44d18147074201dc05180cd01ce0294053805d017a030c3cc85231e1200cc062817b01da0ac40d183a71dbd017e2768a010b55014600b853f0aa215b44fe80cd01ce02940b5856b019d01367ac8fba802f16ac11f89fc801b009431e805f0852399409e81f10c5a0c6c0898799001a2f8c00b84b3075e163c5ed88ff0ada1b3c03083ed0331005e02f8e65004a003431981f91cca18b427b8a090d9e0e32006c02500be399418d81f10226009c3cc862d001a163c1e68536801b017c7328633004a07e4012805f1cca0c6c0f88113004e10a409e879904f218c4316863301260e4c31e832909ee19845048679017e005c1088a0b092a0e7c12185c3088e03f409d88fb01320134028819f001a33e41fd8cf6802f017c732802709ee18f431686791412005c2cc85c2802f017c73286330c62009418d81f10226009c3cc863d0c5a19e405f82a5002e04ec22384b71f75005e02f84f71cca0c6c2148631012e005c22140f58ec632a205fc49307d210dc23383c080bf017c5b3805f004a083c27b81fb01d62f8c01380bf0d622b4a05fc0f500be009410784f7004e02fc0898979013607ac2c181ab128a065a07ac20f00be13dc0fd80f4841f3a0402f41b390e6088c3f34199874a396c1be404d8132151c0264091842e12da02fc091004a00e402f86d308f2241a048c39f00be1b4c013802505ba024402580db02b7074407dc3d10f31036e2d581eb0136008413283d6812300940138f5900be1b4c05f81130122116c06d81d1180639b206dc0c10b5607ac04d820f07ca008407d83d6812307e4312862f094624ac2de85ab0136065a02fc39f004e13dc3d98572809f012c2598462804f009404881f10226399418d862d11da04f4214805f004e1c3436f804f09da0a8c0d980db074a2dc414e40db8c62189c170826907e6065a013c025012207c408988ed1cca017c11785bf009e009c1cf404f8c6610a45ed81f90b56016c2bd40278122399418d8429004a017c13482e103e2044c318862711da13dc259802702761e6454680db046d009e04888ed004a13dc0f884b3045e0a3c08985c1153e399418d842900be09a41788493012609f41d080170332110c3f7815b04d608541168cdb1932327c15d8cd908a2009c062804f06e909ae13588390b26048a126c54700a108be732831b0c4e) (ReplayFast.packedGroup 6 0x24bc0f9850901260c74184816e806b009c73286270c6607c408681070fbe12ec000863d006a013405e811f028501360138e65000212ec3ef81f1020e1ecc01ac6270c660fd417d40278002009c27580350c5a3994026805b0ab2013a02dc04d006a18b473281f3008e009c00084eb025e0e7c02d81d100be271c310862b074238e42e8405b81020302027c1e111da0302026c0350c5a07cc310862b004e00040018e67074201a42e84035873e000401a865f062e10a401383a1031a01345a78bef0e1a078409b404d8cbe0c5c50a8e91085218f419882db069208ec29a8271029a142c4e24035873e009c01a800105f20bcc1d0818d180e142c29586b101da0f2c319862707ee174201ac027000213ac026804f0e1a074c0f0802f0b5603d41d28235031a00d4076896309ce10941bf805b00c103d60268589009f013c1cf405f81f62fba027c04f00be07cc318804d004e00043d484eb0742038418182c1031607940a1405f8002009c0f98c0f05ca013418e8a2f0c4e18cc1d0818d017603b41f885d0809f013c0268047065e009c000805f02720f2a027c04d04920b940138c0f03b6011c00084eb074201a40c680bb0a1614ac08b801f01e20f843d688ff07ee013c26c405b89ce2fbc1d784dc809b07c473286270c66009c00083a100d2174402d8bef0fa1009e00080f50c5a009c0268267028f0b6c2f1404d804e03d4000804d11da04be5b380c58c5a399431085e3068a306c001812b034a27944bc404d81ea18b473281f3018a03040f0804d08820fa4091c6750ab5031601380f50c5a39941cf80818c5208ec06982491cce00f2013c0f50c5a07cc73280470002034c0408267004e1e9c08b408181ea18b4732839f1eb207cc000812316ce188433a862b000602fc0628e6709f212cc226848701020e7a091c0f50c5a399409181d303c203062d580c0824703d431681f31cca011c31086730c56000409181db039223fc00180bf018a399c27c84b30f32051c25240f581ea00041338908824715cc1cf40f5825e000432f831701ea04bc0918000829b0c5c1e5405f8c7a017a040c2e905e60204603412f825e242209ec0ad156104be43f8001025e0fd416e827f130904be43f812f0279051e21583e8827b1e4c000813d028e16ac2bd82dd1309051e2f3832f062104f673282a50b5615ea097c0391221048e18b82dd0de5047e328811f0385019e03384e0823f0fe407083a0820b0fd42bd40fd862e03d616d834680b7142402d408181020e8435784e081db01a44d3812e8183030404f40e382da222206dc469092d0316733811f003e240a05fca6b003e10c205ec2bf036102b605c80ad060502461ff8421081211ca012c091004a10042098dde8123376c67b84071bb1017e0e8853500bb0a0c60880228093104c2038dc8808b192424d403584b62582006c03502c10006000800d0b8a07c2000c00d000204347968f95181a38f2006c001001a011405e848d129d0116000855d000200342788111129e12ec176892f03e60684316856d008a063c14d816e808b04440f9862d0ada253c28488bb074900363698001008a012400683cf00e9003600080450092024c2ae81fb01d6024402583e1003e0ecc10380450122012c000804901260f841d7855d03f603ac02e800d00be0762049c11106e10246000804900ba07c40838259008a142400085d300ba10a409e814f01d601241f088ff075e017e030843d0ad90126000804500be1654024814f01d61552024c0450002017c2ca805d001a10a42ae8509009221dc01c8b7a80bf0f6c1c881110ba62f1410f405d808a000402e805f0aa60f3c3ef405f801a000402e85ab08f21574048405d801a0004022805d0a9e15740fd891e80bb16ac4d583da808b0004399805d1cfe2e2c07580450e5e000402e8e7f10fd0176000855d00021ccc5c580eb001a124c397804480a32a94249801f087210ac0a48a34808b00042ae805f00021ccc0a7863d17ea024c02e804511fe10a460a805080bb024c000805f0c7a2fd4399814f001a02fc02883e908ce0ffc60a88fe80a3024c000805f0c7a2fd4399814f01d61c3400680c10b06014402e88fe817f003402f80010e66053c049863d17ea10a447f83ff08ce0fa2049c0010e660034048c5d51669017e000800d00be064c33b8e7f08d22a5424b405f80021ccc0a7800d0926017c0228af280bf0034249863d00021ccc0a780eb0cf216ac60a8a01001a16ac09e88ff080615ac12782eb0b8501161e480450822104c68e40459a2a1064701400d8122017c022800d0b6e168c2a581c2801b0244000805f008a02f4088800d097612340f985a901c62b4a022c00109ea13dc246819303961a8c02284df15a50116088850d008a064c280862d09be3a5404981b480bf0244000805f0cde3a1c2d186210c4e2ddc0f9811107b5017e0488001039602fc08885d300be087a05fc001039602440a783db01d61e4a05ec55d09e1024e14c8530812300044a7855d1111017e31584a300962f8c1ef40519bea0ffc1bd8d1c809f149c1f2402599f20fec67d4001804a00041bb846b05ee2a8201bc50907621e62019c18d0741009e72d83a0802f06341d2400d838619bc31384b303e500060128027000239940f8862d0636044c2b68799001a0f342c785c316ce000421481f1004a)))) (q (q (ReplayFast.packedGroup 6 0x17c04a80d18cba0342008c011021e05ba04ac0b3003602b4217813701ae06d404a8013021e1dbc074413780360ea4059813702ea1a740a4801d0022007c1a386690cbe13da09bc01b075202b4059827302aa055c0c78003021e042418186db0a4a0b041db8343026e0b640fc84d1151504de05f81e6823f157407240d18b360824068811f0731015e33080e500360e7c16480570aba2ccc58d877d166d04be1788b23024f2b9c2df863913061ad2072c05f14de017c1cf8ba1012e015c07f82c9104e2414466877d12a5036e07280da823f19742cd82090a060b9439483f70bb903fe2cd820904ed029e339831f16ba029c31186f281d3145408789f481c7166c0ce40bf86422fc2053c31f0d161dfc05340bd9f9e0d1202fc82f017a025c02f40bd80c615740c0409b96460b9c4e840938e760d641af880e80c7025c46b83531199017e1a98a0280bb01345c980ab04f500ee3308029005e238443440298c7a19c408f83170076038c01487230d1605040598b4904de1e4402e805b8cb2249a014c03b00be2e7c08f86590ce200bc5378029011e050c083806105de1c9c3a28155057a016c1834061820e0c5c31e81cd0dee1a541c5847c805300ec02f8b9f023e196418b8671005e18f4014817701d2050c08686f7027a082c0a68721069216ac269402981c600ec02f8b9f023e196418b83390ce200bc31e8029020e04440868bbf09e62e2c09e80bf161639141c583bb170205340f58bd10b7a08f4222844b154a021c0988e3512fa33946da8dbb1a9236fc20081268053047c537803b01c6196418b802f03e2057c0148b7f02de010c04d834c805300ec08f80e300be29bc0af802f03e22e7c1808659062e0ce4338863d06520bb416b85bd03a213cc5c58fad017a007c07f8e1302ae252c38a8063016a10cc5e6844504ea154c0308029000e041404989b8817b16f417683170c7a04dc6028151154a0e2c222405f823e00ec02f80bd0c7a0c5c0bb804e817b097c02f80e3023e00ec32c83170ce200bc31e814d03c2073409784f3028605c437b85ab0179051e3f8836110c102f631e8671077600bc05e412f823e1a4c01d40e9823e00ec32c83170ce2004408384a902b607c202fc11f062e00ec02f80e31631017e01781110a020bb45bf805e81c7047c01d831701d21c8c212814101c503a6074803b0a22047c2ed858b010903a60748511023e176c2c5803b005e04bc0a68b7f029239e405d412f8c7a397432c8671005e10a42c18b7f025e170c18984ab10de1ae40a340e9807618f472e811f0cb20c5c3388bad05da14d42df8657096205340e8805f056616fc28885db0cb213d443781910cce257a014cd351a3a359c6b1802901d104de0a4894a80bf04dc0b7804300bd05860868870825f00bc5bf811102de21bc0974105820a230a0adc2d7028d05462a680be82270f9c5b440bd9f5a02f201dc11f062e00ec16d8244807718f4338811f062e050c3568151022600ec0a641518286044c08f8659062e00bc0a888710299054608f814302160c5c338863d0d5a30140a6c429023d051e017863d071d050e748811e827b19c44fc413985a212e2082c9d915da276408241378d722e7208fc001023d04be5ce8bab00861e2a08fc02f0972047c1b08bba823f00bc2e54105859e26ca049cb8b09de2c4454982611b5d00ee0e68798807327bc3f7402f8f6630540178093093a000401c803a812700e43ec402f800200ba004c093001220aa049c0f70736024a07dc4ed1d1d03de45c80498092101207ac0ef068d03b611e834481cf0c5c0a340e38cb20d1c0bc8224819b387411840c587a228e205fc3870eed02f6048811c814f03dc11540978852025a052c5e908f60ee204ec0010de1025e000818081271dac3ab84130f1902066a88ca50802354a03fc4e3085a07ea034c11313e9003603f8069001901fe6ec8cf708163772034c41707fa33e2033ca8f0895017e0b7809500b702a40a4405185820c12004c0090131013655b829e807714b45674035855e029a017c1811109009e4db81f2801b33f42008de08003009c000809d001a0e92013c00103e23cb41d2800106d207c2000c0270aba000401780270d2610a401a804d0e6a0e7c124803b05e6031201dc02f085200040138693006a013439a8e91073e041c50a8599049200ec13e81cd052a014472888c680a302941fa8a59019e18a433984bf019a1a6c03f805101cd00ee05685830eb100d601783170002009c31e803513a6013a01ac02f0002197c5a7402f804e15740138001006a18b40f98e650222013439c802f0b46078402d402f8002009c01a862d03e6044402687391cca00ec027802f0c521884338862b07ea2a2c3478f9700cd00ee0008027006a18b40f98111009a043473286210cea18ac02d8b3d0076160c1d08151000624ac05f405b8002009c01a862d03e6044402687391cca188433a862b07420624076815100060e7c23780bf049204f4226404d89f2038a01ac027000200d43a5804d05da078459485bf0c32187473287df075e189c1c682fa809b009c000804d1d1200d431e8e1507b6013c23f8021003e00543c883f5012e1a6c23883a1031227141cf404d804e00d4027847f0099013e3ef81cd03be1ee2026c027000216ac4448111020a07ca01ac39f006a22240138111129e) (ReplayFast.packedGroup 6 0x31c5cd8bf70f420fd41e080d593ae2a2a063c4a10aae197c114816313d502ee27b805f0cba057a043c00f1649016e4718346807f0354007889100ba021c05d86c50942197c31d820900b6167c01f896702ce231c20e40bb801e00bc043805d116610942f68bef0786295c36284e7001e00bc45b84a10c76016c5cb81150b0a19ac578842300be000c2b24087810e00bc31d871b17f62bc2053c5c70d021614193408780ba029c2c585110bb602ec32c802f0e362bc40c8808702b2055402d886e814f0174017853f0cba08240af80a70b3e1c6c578848b172a16e40a98167170e2b5a053c00f005e22cc299865d041222742f68647116e171c283849f0cfe1de43af830b0689018e35e8a8880bf017c33483d5021e07f202ec00f114d016e19180ef018d003e007800100b61f44007855d014d016e00780a700b61574084405b801e029c02d855d01120daa02dc05d000e016c06b80ff00c6209c320832b012904263e0835f0f8903fe0e08bd680b703fc00780a700ba016c2ae87c280b7001c37587670aba016c3e240ff814e03fc053800f0aba1f6a053c00f000222240078a6f014e017440340a78212207402e81c109c6001c5a285c90206228c05385330a86212a084c0bf00ba201c454812f000e003c5b38a1d13e6208206bc7fb06be1f72063c20916c1029645e835f11a1018e537800f801e018c007802f0d26216c1b087ea8113197c52b86c5022a0c8c492400f8cc21c6c0968089001e033433086c517de040c1e18af100ba1ffc06b8019102621041878544811304b43308109001e204c02e87ff000e022442e87670f6d022633084c7000e016e093873f0dfe233c3a1400f825a01741ae87fb019a001c330800f084a2fbc2f683c301ae1bbc40b873d0032383c38386bd0bf613f43a3400f8cc204241ae881b0c8601743fd87870f12001c33083390cca1d9c3b287090e92383c398849f014a17b402d86bd01ae0224299832b04c21d741e383c5018e06ec2da831509f613fc00784c906de39540b48120814b0d7440d8661098e1c4c2478810811319943b3873f158a1d0c410405d80ba04ac2148e91014a001c06e809f0cba018404487d082570174000805d005e04da044c05d00021a4c031c02f01c9017602e812b0aba1f44052805d011204ac003816d00c60e7a0b6c63b0cf2027c1d0819500e1018e2e0829700c504ae02e812b05d602fa095c39f00b904062548100811311fc02ec0a50cc2131c02e80cd0112295c09640898412259c128874f0256071a02ec12d000e02943ae805d0cc2131c104815302ce06e40448af082cf302412a8bff04a1022604485ed0c82059a073c62d0c3e3852044c63b179d00460448010814b05c400080a502ea05c40bb816d085207340ef8e9102fa039c083813709160b4a0bec5bb085207345f78e95006e000a0bbc1710cc218f40b685bb01ba05dc349817b847219e20bbc0a501c903f632e80fc82eb05c40008171014a05d44444113862e39940e681131d2105d634980e482e7041c169417182da029433088ed098d05b605286610a7e16aa0b5c3610fdd03460c480d0814b11fc104816d014a00bc0b5812d0cbe139c52b805f0e9e0d12095c12b16c105b623f817082cf0cac06b41638e9e248a052c16302ce1aac052802f025902962cf802f0cc22e5c02e800702da170454385ed0dd61db43508767014a12d20b3c16702e300bc066416d82d6059e175816682d719840178af082cf082432e839d13f60a24471416388fe00bc38c40a581ae171c052415f864208041a24151811e1a240a8815482b7000404e855d15510546078811a829b294c08d892a82870a1457c89d70c2d05063108458827b0084525409d813a1f1c1a987c4823f11ec1b2404180823f42031c063023d04de42c83610fd1047e0718ae8821301745cb40e58aee1f2a031c42900c5038e48080e50852042423f80e501c603fe21280fe81c71f6c02a87d7023e1f440728429118a038c097c65d0412001c37587670e7e1d0c37f83c30206183c0fa40e389c6015407181278c4a18cc7e5411f81ca10a44664109919a0d7c3f440ff8cb21bb4074c20913f60a240bc40e581ca000404940e581ca0d4c46b40e5805e2332071c21f0a362f9c0fc40dd805e11aa06dc02f05bd025e267802880bf128c53440578c7606da02ac09700ae017c21d805480bf017c02b80970cc2131c028cba10b36038c104850304aa037402840d793162082068c65f025612a45e140cd955e207202ec4e503aa0d7440d40418082017205fc717103902ce31782e703e902564a9882080ff3f3c570827b003a0d2a02bc05f0cc2015c27180950ce202cc05f8889168a01fc2e4810901ad02fe7aa81cb01b502ce02f809500ae138c0598ba111120e7c07f8535025e11dc29a86ed0cb219c41d4881f019a02fc28c81e7085902ce02b8095084a0db204ac661073e034400d809500ae138c1cf80d10cc2006c06d805f016609cc4448b4500fe17241ec83d1021219a429280be81b739fc06d867681a30e7c068866105e60252068c0d110fd035e1ec83d1066d03463e8839f00be035c17c80d081af015c271805f012e2e8422d80ad0a5214bc2078343076e087c28d8e6280af017c53780e5073e198400d8057012b0bac2df821905e2049a02bc66101ca006c08f8057073e)) (q (ReplayFast.packedGroup 6 0xbc7ca8033060218f427a869314721ab406480e5020900fe21386e4807b003c005803d0d26222a019c1e10851005e748800a8027051c45740118002002e00880170016003c00984eb0112131c31c85bf0082173c0198f550326306437a870a8067003c00b8011002613ac044800b0b7e01042e781e3098e23b4388863914de14d4019811900c2129c1fa89671436083401f8beb0dd100fe275803f000e2242020c013002e004427584c70aba003c00b8011002613ac044800b010a0104026403f89d6131c271888f112200fc449404d886a2242020c5bf00c62fbc3628a570aa6045400e80408027003c00b80130e6a022400585bf0e3a18e40bd80338b7e14d410e86390cf2157c03b40138022005c01984c70aba005c01984c70016003c04485bf00ba01340a784f50026015400780890b2e15f47d681a880ab131c2a980e31639013600780890c7216fc02e85970cba19e404b862b00aa017c026855303ea2cfc443405f8c5a02f202ac62d0cba036407a8114806700442cc800f00c90046005803300aa005c02f84c714de004404a887f0b7e14d410e855f0482054427c80d1011901560058095006616fc00b805f098e29bc00d805510fe023c3a6806705e214c202ac03300be154c02a8be91111017e008865f038616640194011802200cc00b807e802300cc008805f002e002c58c805d171613bc009c01300de03ac041405f80660254008800b09ee21fc53c805e8023002c53780330b7e025400b8e8f00ba13c4008806f05ea03fc74a40618e9e008c171814500c1015602a8b24811b1c4401181e304b1015e02b824c802716fc00981e3011a1dca04bc5bf03c60f6410c4095802e02540528910812b1b1c01940898d9622ba00bc00b0876005a028c3d30135005e00b800f00a22d54032c0fb1115014623f800a802f002c21d80328017005c005866115e2005c005812d002e003c005899d00a2198426383d30166166c29c405180161c6400b400b801615743e7800b0aba014403287d080a3002c2ae803d801e1f5a00bc051007a005c03fc6c7098d0146005855d00a101de584800280a301443ec40658b7a2fa41e98bdf00ca3d644954065873a01fc495406186460402028c6c70079005e00b803d00c2166c044805080c7139c5954061807a169c448803d00c2002c07d803d00c6166c29a8539140d018e00b800b01f600f431c865d0412166c0288535073214e40a981970372077403b8935152e0c2c0818063065a22dc40688b30e0209840328e07158500f604b800f001603ec4574017801600f417c8017012a169422f8489092202ea01ec03d012b002c2ae800b012a025e007888a812b003c07d8914807f27cc04a400b801602fc00580cd16ce00fa044c1dd011100fe01f88a4811308244b3874f12b2198a030c65d12f2165c030865d12f2165c5d083990096283a03fc043133d01861048398807f00fc005835f103900fe3f7800b019a00cc2ef803c8017002c453403d807a1bb432c859b007d00f62cd85350a06082401e8475073e0b942ee400b8016034c2d3803280171b1c0078b2f1d1e1ecc74084e901121ecc005405b8b7a098a02bc215013100ce450800f8cba016c03f831700ae00cc007853f012e1a4c2148e91021a03a40e687a3047a2c740b980610916030204bc057001e1f62042c65d143101fe0198057098e003c02d855d0fb1017632e892680b7017402bc6530386167404b865300ae070c74384ed006614fc02d83170fa210a407481b91cd20d14106856900fe021202dc0570ca63a1c04b84ed018e016a04bc03300ae194c74384ed0fd502160008085111901fe2c5809700fd021644788930b8e07dc094870d157501fe288808480b720641ad885a80af194c31b80ad00b60c5c7488429008e073402b807f0e6a2dd474384f1017a044c58c81730c021b9203fc05700b602b421481cd03723a4402380330002242458c885f02e611ec3f788a50b0e0b542f787550e7e1b0c59840578066016c0568e910852011c0e680d502160c5c0008b150d2606e448788f1121a07dc2e380571151016e056803301a629bc47680330e6a160402d890912d2229458c8a0d166e2cc42e0808f037e047c55c405b8066034c39a858109963a3c2748109114a043c74784e9099600cc29f801110fe306426586530c6e1704047807f04c6016c0f6410f8b02243446889130dc61cfc360410992de24b44b9897512e2252432385330dc60c3c24f875e81ff145c092407f98321c9c3a282e100fd03a618b842902c23a42056c889015a035e34987d481ab1a4c45e40ad806602b4069c7ef10be0d6c40e406780ce124a056ce810742034c60c80330e6a3a3c32980d7073e063c05686db0bca035206bce8f09e200cc069826701130e8460c818f0111034e019800b873e0e840058e810751016e00e832100b5021e04380d281130e7c04480ad0db503560c7834307f24032069c2c30ec232ea043c227042a08b4668403f93f61dd426a80e8806700fc019800f010e031e2ae87d081130de45be40878f662cd2019c03f010e1574019802f011100ce104865d13f60a240198130817708143424087807e29bc3d9803f001e021c5b38911017614fc1cf82090942155c31d802f05ee0b9471e80d30aca031c02f40d38c52034c73380d4818f12842ab863b0aca) (q (ReplayFast.packedGroup 6 0x2d5a026c04d00a201b201ec03d005101d641d835510c901be037821b0442328a037cc9f0466350201ec03d0e810166043805880af00bc02b801a80db0cfc6a64051809a0cfc65184011a9d013609f8cd080933a04014402b8da601440178049009a00ac6c284011b0e15ac0438042805700bc01580f70ad6365c110801a805713ac2908007000200bc194802b008608844d8858316fe0974099813f01b600f41c180811b8613146e3404d809213ac064802f19de32fc2908cf10f1e001c2c18b7f04ba04cc39b804c809313ac01780490ace001c0368cbf19ea16642b585630b062dfc6688933071204cc2888cf1194633a419f867d107d01b620980cb1b0a159c6e9813b1b96117403d8007005e16642b5858316fe364c1c48133057208846e88d4d09060dca01fc29508c5000e425884500da014c42780670f92211c2768075109a000c0e0803f02ba214201fc03f00d21cfc3aa806f10aa171c1b2875308f639fc4204075953a18ac04140038006019a037c84710961a64033406d805e000400d8841000e0d5441440698d8606f400d802f0382014a01fc069109a00fc2c0855f108900fe2c0803e80d301b4034885080db3a0403340698b0a00c2033c853000e20a41a9835900a60166017801a800701643d9801b037e170406f853f065217041c68629015e04f40038003118e399c05c847113c62a3202cc06700b2200a033c01b000e0d443fe4063810e006e00d87f90fd601a434c87ee803701a4740806700d21fcc00d87e300c62bbc31b87f10b862fec3e0406380d218dc5f287e88037019c3f885330fd601a4021806304ce1fb400387e10c920e1400d87dd11da1fd434189b50ef1006e00387e10cf601a403387f100363a0478b40438fd61f0402187e880d300843fb406793620152032c00100a5018e003841a8067001c0194061800e29ea025c04b0495017e2c08038801f003c515405d865a001c186883c80b71984011405380a6008c40e864f00b5014e40e805300b2206202dc7bf1031016632785a1030d014e41280218cc2014c010405580420004011403980761b3400388a700722e14017881c80a3014401d802f0fde0d54000885e80a7001c0ad4051807601060038834807f222401dc03b007e1f645ea87d0807f00ec003809c80771574366802080570134017881a8047001c0498825029620f2010c0410075007e180838d052e2f6a00ec1c10f760ada00dc649070a0b2a005c5bf0c72023c00d800b149e2f9470a8e1701ce050402d862908a6234c05a80b702460874029827b03ae00fa005c08f0b7e18e4028800b00460074010801f002a0f3c169847d0cf2149c1de86730e3e05ba00ec0510046002c2df8639003a121456d4023803600bc0f082ee803b023c2df844900aa02e4028801b003a075c00786e50056016200ec023003a023c00d8fd900b3016401d4023811e16fc224808b00aa1d341e980231ca205343a28a2702ad01562df8a248017014400d8715011e18e470a800b0245014600d81cb159a168c12080030866175c38a401b8c722f3c02a80510aa611f43a6846500ba064c4f385a30035017602880550aa61d3404785bf0d12293c07889bf029202a426f855d00cd014604780510b7e18e433c862b0c4218a43168fd911a63994029801d0236055a02ac5bf0b9e090404680550d1203c452740558c722f3c2df818900aa1b9417982e10cf227140a186210c52000c236857480ab063c0478241011a02c42df828b00aa02e416289db0866126430b40558c7200ac33c404d800e20cc3f6804d06aa000442e40538c7207fc33a8634808300bc020404d8fda0d4440d4031806201340038ba910ed00c60188001102a1ecc003882d06a21f9a026c03100022052018c03110ae001c1a74031800e00bc0268031126d0136017804d06aa1f9a026c007005e00c44a6404382220d5a011c1e3039e008a020c007027100f62b48e848077001c3cd4037834e07bc0178796806712e4017879a805b010c1c081ea802f2c2c727401380261ffc16a82cd1015004e16782cd10c9004614b8300801f02e47cc400d833602d4070830680171c544f34007801a003c314803d000e25e42cb861b14c1001e005800d0cbe0c5c1a2800b005e0c5c006865f001e10a4315862903e619cc076803d03a200440098001110600cc18080c9020a001c04f80fd020e01d41fa807d1d36028c2a9869b1e02033c029833301860aa403c83390ad204a40508461072a059481c82908027031427380688023222406b800a801f0034005803d0a6a24a4214400d801a003c4bc859709ae003c0058317001a25e416b824703e5003e006800b001e00bc0088b1500250036005803d001a1ec4014400d8016005c008802f007a00cc1808f950d8e0034016809f0192001c082402d8cba00f429a800b062e18f400b87a304160034214804700821b1c0178f95041a004416b80f30ade251c1238751012222b45f588570a5205ac57e400d8082002c01e8317002e1e8c10586c7005e3e54006862b01d6000c0a7803703f100360058317002e1e8c2b58569008200f410586c70a6a004432e863d05ae03cc4a3804d029e00bc7ca803306020c5c1a389cd02f20e5c42b800d159e00ec17f8b2d005a120403684011ae501362a9842880830044005803d062e005c3d1820b0d8e) (ReplayFast.packedGroup 5 0xe40008021000500062d0801b002600040088359000a0024001400580260014108800713c606ba004c007000a004c10881ad0012130c00e801106aa02ac163807510d20e0c324800b001a15ec4ea8861006201c400783c3014e218a007c581004a11ec0228862801b193c2b581c2801739944d881b910c2161c14388628013002c00440058016014c00b800d004e003400b8015003200440078211003a01cc002801f0045003600b80150032084400e82ab004600342768028802b00441aa80190f9608440088019003a2b7c06e80230602013c00a802905da12ec088803f02b100a6008835510b5008e007801100de0cfc19e8022801f004c0008017001e00441aa8007026613ac42f402399a608cc6c8400f81de03e4005800e803b00441ac8e8100050066032800b86be002a008c21100aa010400886d28027084402d8012802f084402a401380a6002e0058351000e20d436983510023001c27688308017001c1a8883c801300240294003914e2214008801710ce22cc00980530fb2002c406801d115e0064001401d8022020c31485b31121002e0c987270b82002c047868905e60bac57f80b101822fb40a64011802e219c008801d020622143ec808f0a190076442801d00ce19cc0088bed112100760098053037222cc01188af0a66150c2c0803a8023004c00888b7004607a400b8b6710cd00460098053101a008c45988af0372177c008805d0e020ad402f80688023004c011880d115e22cc029810311221b1444e8007107a192c008849f1329000e001805f0039008e00980230b3600e200bc01300c2014a009c0010065004601a8030801f07cc0294009800e00a40c286990e82193431e86710026003c023832f0012004419881830a920a4c01b40118022004c007832f008e00a4326863d030a13ac34c8671002e00bc7ca8001007a04d43a08049071a041c37b85510ade1a542c1811d0e1a006c528804d15760b5444740098026003c014864d0c7a061427586990ce2005c3a08e37005e1b44004838d020e1544437802d02a900260088013001e011c0c28029005e3e54000803d09d6193409a86990e8238dc31e867107ce0cc408b854900d604740288561001214845ab4011801e0004024802f0c7a004472e400f830a00a401780131f2a000401e86990e820124338802b0e1a010c0078e850ace1b7c08e83db00ad010e01780131f2a00f4031402b800200bc0098f95007a01241808058802707c4014818500021a643a08049005e06e47348043006201b41808013009600aa036c029030a000434c86710e1a2aec017804306aa2942028c5670712)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35595 : (runProg 6 (evenMask 217) (s35595,get4 s35595 0) p35595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h64 h69 h76 h94 h95 h100 h109 h115 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u48 := (R u62 (R u46 (R u45 Z2351 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2354 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2356 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2358 45) 46) 62)
  have good : Claims4 f s35595 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4773 u12 12) u38 38) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z945,(R Z5364 u38 38),Z945,Z945⟩,⟨Z1822,Z6340,Z1822,Z1822⟩,⟨Z2923,Z7835,Z2923,Z2923⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R (R Z4855 u12 12) u38 38) u76 76) u117 117),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1079,(R Z5514 u48 48),Z1079,Z1079⟩,⟨(R (R Z2054 u38 38) u48 48),Z6668,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z436,(R (R (R Z5005 u14 14) u38 38) u48 48),Z436,Z436⟩,⟨Z1230,(R (R Z5673 u48 48) u100 100),Z1230,Z1230⟩,⟨(R u45 Z2310 45),Z6857,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3568⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R Z5196 u100 100),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1558,Z6048,Z1558,Z1558⟩,⟨Z2666,Z7500,Z2666,Z2666⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z978 28),(R Z5402 u48 48),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1838,Z6428,Z1838,Z1838⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4883 u12 12) u48 48) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R (R Z5568 u48 48) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z6752,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3335⟩,⟨⟨(R Z514 u12 12),Z5071,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5732 u38 38) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2485,Z6883,Z2485,Z2485⟩,Z3647⟩,⟨⟨(R u1 Z817 1),(R Z5224 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6120,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2701 115),(R Z7604 u95 95),(R u115 Z2701 115),(R u115 Z2701 115)⟩,(R Z4286 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4813 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1002,(R Z5436 u48 48),Z1002,Z1002⟩,⟨Z1966,(R Z6500 u95 95),Z1966,Z1966⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z336 7),(R Z4923 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5605 u38 38),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,Z6798,Z2196,Z2196⟩,Z3390⟩,⟨⟨Z631,Z5100,Z631,Z631⟩,⟨Z1358,(R Z5801 u48 48),Z1358,Z1358⟩,⟨(R (R Z2581 u54 54) u58 58),Z7216,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z882,(R (R Z5270 u42 42) u48 48),Z882,Z882⟩,⟨Z1706,Z6204,Z1706,Z1706⟩,⟨(R u126 Z2818 126),Z7683,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4733 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4832 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1032,(R Z5470 u42 42),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z6600 u95 95),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R u71 Z368 71),(R (R Z4967 u14 14) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5637 u48 48),Z1210,Z1210⟩,⟨Z2241,Z6821,Z2241,Z2241⟩,Z3500⟩,⟨⟨(R u7 Z713 7),(R Z5136 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1412 28),Z5976,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u115 Z2640 115),Z7273,(R u115 Z2640 115),(R u115 Z2640 115)⟩,Z3837⟩,⟨⟨Z908,(R Z5320 u48 48),Z908,Z908⟩,⟨(R Z1762 u100 100),Z6272,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2884,(R Z7778 u95 95),Z2884,Z2884⟩,(R (R Z4753 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u115 Z952 115),(R Z5372 u38 38),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1826,Z6356,Z1826,Z1826⟩,(R Z2929 u128 128)⟩,⟨⟨Z290,(R (R (R (R Z4861 u12 12) u42 42) u48 48) u76 76),Z290,Z290⟩,⟨(R (R Z1102 u30 30) u54 54),Z5519,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2064,Z6684,Z2064,Z2064⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨Z473,(R (R (R Z5014 u14 14) u42 42) u48 48),Z473,Z473⟩,⟨Z1234,(R (R Z5694 u100 100) u117 117),Z1234,Z1234⟩,⟨(R u45 Z2415 45),Z6862,(R u45 Z2415 45),(R u45 Z2415 45)⟩,Z3591⟩,⟨⟨Z787,(R Z5201 u48 48),Z787,Z787⟩,⟨Z1569,(R Z6068 u95 95),Z1569,Z1569⟩,⟨Z2680,Z7518,Z2680,Z2680⟩,(R (R Z3987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4799 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,Z5417,Z982,Z982⟩,⟨(R Z1894 u38 38),Z6444,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4888 u12 12) u48 48) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5582 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z6757,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3355⟩,⟨⟨Z519,(R Z5077 u38 38),Z519,Z519⟩,⟨Z1288,(R (R Z5754 u42 42) u48 48),Z1288,Z1288⟩,⟨(R (R Z2501 u110 110) u128 128),Z6977,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R Z5236 u38 38),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6144,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2710,Z7621,Z2710,Z2710⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4817 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z5441,Z1009,Z1009⟩,⟨(R Z1974 u110 110),Z6516,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z340 7),(R Z4934 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5611 u42 42),Z1182,Z1182⟩,⟨Z2212,Z6803,Z2212,Z2212⟩,Z3425⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5108 u48 48),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R Z1391 u92 92),(R Z5857 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2590,Z7234,Z2590,Z2590⟩,Z3803⟩,⟨⟨Z892,(R Z5276 u42 42),Z892,Z892⟩,⟨(R (R Z1734 u38 38) u42 42),Z6220,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2828,Z7705,Z2828,Z2828⟩,(R (R (R Z4737 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4837 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1046,Z5480,Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6616,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4976 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1217,(R Z5648 u117 117),Z1217,Z1217⟩,⟨Z2271,(R Z6830 u95 95),Z2271,Z2271⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R (R Z5150 u42 42) u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R Z5996 u95 95),Z1461,Z1461⟩,⟨(R u115 Z2646 115),Z7440,(R u115 Z2646 115),(R u115 Z2646 115)⟩,Z3860⟩,⟨⟨Z912,(R Z5340 u100 100),Z912,Z912⟩,⟨Z1787,Z6288,Z1787,Z1787⟩,⟨(R (R Z2899 u54 54) u64 64),Z7799,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R (R Z4757 u12 12) u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4785 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5379 u42 42),Z970,Z970⟩,⟨Z1830,Z6392,Z1830,Z1830⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4866 u12 12) u42 42) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1108,(R Z5529 u100 100),Z1108,Z1108⟩,⟨Z2076,Z6704,Z2076,Z2076⟩,Z3318⟩,⟨⟨Z485,(R (R Z5040 u14 14) u48 48),Z485,Z485⟩,⟨(R u57 Z1248 57),(R (R Z5703 u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2435,Z6869,Z2435,Z2435⟩,Z3610⟩,⟨⟨Z799,Z5209,Z799,Z799⟩,⟨Z1579,Z6084,Z1579,Z1579⟩,⟨Z2684,(R Z7579 u95 95),Z2684,Z2684⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4803 u12 12) u42 42) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z5425,Z986,Z986⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6464,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4893 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5592 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6765,Z2171,Z2171⟩,Z3375⟩,⟨⟨(R Z541 u76 76),Z5086,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5770 u42 42) u48 48) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2507,Z7017,Z2507,Z2507⟩,Z3716⟩,⟨⟨(R u65 Z853 65),(R Z5243 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z6168,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7658 u95 95),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4823 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1018 u92 92),(R (R Z5454 u38 38) u42 42),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1981 7),Z6532,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4945 u14 14) u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5616 u42 42),Z1197,Z1197⟩,⟨Z2224,Z6807,Z2224,Z2224⟩,Z3445⟩,⟨⟨Z689,Z5121,Z689,Z689⟩,⟨(R u28 Z1396 28),(R Z5869 u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2599,(R Z7257 u95 95),Z2599,Z2599⟩,Z3824⟩,⟨⟨Z899,(R Z5295 u48 48),Z899,Z899⟩,⟨Z1746,Z6236,Z1746,Z1746⟩,⟨(R Z2850 u51 51),Z7709,(R Z2850 u51 51),(R Z2850 u51 51)⟩,(R (R (R (R Z4741 u12 12) u14 14) u42 42) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4843 u12 12) u76 76) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1060,(R Z5493 u48 48),Z1060,Z1060⟩,⟨(R u71 Z2019 71),Z6636,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z4984 u14 14) u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5652,Z1222,Z1222⟩,⟨(R (R Z2290 u76 76) u100 100),Z6836,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3528⟩,⟨⟨(R u71 Z736 71),(R (R Z5174 u48 48) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6012,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u115 Z2656 115),Z7469,(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3868⟩,⟨⟨Z916,(R Z5348 u117 117),Z916,Z916⟩,⟨Z1802,Z6304,Z1802,Z1802⟩,⟨Z2905,Z7810,Z2905,Z2905⟩,(R (R Z4762 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4789 u12 12) u42 42) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z5389,Z974,Z974⟩,⟨Z1834,Z6408,Z1834,Z1834⟩,(R u121 Z2950 121)⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1118,(R (R Z5544 u42 42) u48 48),Z1118,Z1118⟩,⟨(R Z2081 u100 100),Z6718,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3323⟩,⟨⟨(R Z489 u76 76),(R Z5055 u14 14),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),(R (R (R Z5710 u38 38) u42 42) u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2449 u109 109),Z6877,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3633⟩,⟨⟨(R Z806 u76 76),(R Z5218 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1614,Z6100,Z1614,Z1614⟩,⟨(R u115 Z2694 115),Z7586,(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z4201⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z990 28),(R Z5431 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1954,Z6480,Z1954,Z1954⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z4903 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5597 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,Z6788,Z2186,Z2186⟩,Z3384⟩,⟨⟨(R u45 Z615 45),(R Z5091 u38 38),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1341,(R (R Z5775 u42 42) u117 117),Z1341,Z1341⟩,⟨(R u121 Z2542 121),Z7185,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z864,(R Z5256 u100 100),Z864,Z864⟩,⟨(R u65 Z1700 65),Z6184,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),Z7668,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4462⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4827 u12 12) u38 38) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5464 u42 42),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1990 7),(R Z6584 u95 95),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4962 u14 14) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1205,Z5623,Z1205,Z1205⟩,⟨Z2237,Z6812,Z2237,Z2237⟩,Z3472⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5126,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1403 28),Z5960,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2608,(R Z7262 u95 95),Z2608,Z2608⟩,Z3829⟩,⟨⟨Z904,Z5310,Z904,Z904⟩,⟨Z1758,Z6252,Z1758,Z1758⟩,⟨(R u115 Z2868 115),(R Z7769 u95 95),(R u115 Z2868 115),(R u115 Z2868 115)⟩,(R (R (R Z4749 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5507,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2024,Z6652,Z2024,Z2024⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4992 u14 14) u42 42) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1226,(R (R (R Z5668 u42 42) u100 100) u117 117),Z1226,Z1226⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6849 u95 95),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3546⟩,⟨⟨(R u71 Z749 71),Z5181,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u94 94),Z6028,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u115 Z2662 115),Z7490,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3882⟩,⟨⟨(R Z940 u51 51),(R (R Z5356 u48 48) u100 100),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R Z1813 u100 100),Z6324,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2914,Z7817,Z2914,Z2914⟩,(R (R Z4767 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4774 u12 12) u42 42) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u115 Z947 115),(R (R Z5366 u38 38) u48 48),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨Z1823,Z6344,Z1823,Z1823⟩,⟨(R Z2925 u128 128),Z7844,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4856 u12 12) u38 38) u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1082,Z5515,Z1082,Z1082⟩,⟨(R Z2055 u48 48),Z6672,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z440,(R (R (R Z5008 u14 14) u38 38) u117 117),Z440,Z440⟩,⟨Z1231,(R Z5678 u100 100),Z1231,Z1231⟩,⟨(R (R u45 Z2321 45) u61 61),Z6858,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,Z3581⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5197 u38 38),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1560,Z6052,Z1560,Z1560⟩,⟨Z2677,Z7508,Z2677,Z2677⟩,(R (R (R Z3974 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4796 u12 12) u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z979 28),(R Z5413 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z310 7),(R (R (R (R Z4885 u12 12) u48 48) u76 76) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1127 u94 94),(R Z5571 u48 48),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z6753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R Z515 u12 12),Z5073,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5735 u38 38) u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2487,Z6909,Z2487,Z2487⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R Z5231 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6124,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2703,Z7605,Z2703,Z2703⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,Z5437,Z1003,Z1003⟩,⟨Z1969,Z6504,Z1969,Z1969⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4925 u14 14) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5606 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z6799,Z2198,Z2198⟩,Z3412⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5101,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5848 u48 48) u117 117),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7221,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z885,(R Z5271 u42 42),Z885,Z885⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨(R Z2821 u117 117),(R Z7698 u95 95),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4734 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1034,(R Z5471 u42 42),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z6604,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z369 71),(R (R Z4968 u14 14) u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1212,(R Z5639 u117 117),Z1212,Z1212⟩,⟨Z2242,Z6824,Z2242,Z2242⟩,Z3501⟩,⟨⟨(R u7 Z716 7),(R (R Z5138 u38 38) u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5980,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u115 Z2642 115),Z7288,(R u115 Z2642 115),(R u115 Z2642 115)⟩,Z3854⟩,⟨⟨Z909,(R Z5323 u117 117),Z909,Z909⟩,⟨Z1763,Z6276,Z1763,Z1763⟩,⟨Z2885,(R Z7785 u95 95),Z2885,Z2885⟩,(R (R Z4754 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4781 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u115 Z958 115),(R Z5373 u42 42),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1827,Z6360,Z1827,Z1827⟩,(R Z2930 u128 128)⟩,⟨⟨Z291,(R (R (R Z4862 u12 12) u42 42) u76 76),Z291,Z291⟩,⟨Z1103,Z5520,Z1103,Z1103⟩,⟨Z2070,Z6688,Z2070,Z2070⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z476,(R (R (R Z5017 u14 14) u42 42) u117 117),Z476,Z476⟩,⟨Z1235,(R Z5695 u100 100),Z1235,Z1235⟩,⟨Z2432,Z6864,Z2432,Z2432⟩,Z3594⟩,⟨⟨Z788,(R Z5204 u117 117),Z788,Z788⟩,⟨Z1574,Z6072,Z1574,Z1574⟩,⟨Z2681,Z7562,Z2681,Z2681⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4800 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z5418,Z983,Z983⟩,⟨Z1898,Z6448,Z1898,Z1898⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5583 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u109 109),Z6758,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3357⟩,⟨⟨Z535,(R Z5078 u42 42),Z535,Z535⟩,⟨(R u28 Z1302 28),(R (R Z5757 u42 42) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6978,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R Z5237 u42 42),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),Z6148,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2718 u100 100),Z7628,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4819 u12 12) u48 48) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1012,Z5442,Z1012,Z1012⟩,⟨(R Z1975 u110 110),Z6520,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z341 7),(R Z4936 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1187,(R (R Z5613 u42 42) u117 117),Z1187,Z1187⟩,⟨Z2219,Z6804,Z2219,Z2219⟩,Z3427⟩,⟨⟨Z679,(R Z5111 u117 117),Z679,Z679⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5858 u117 117),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2592,(R Z7239 u95 95),Z2592,Z2592⟩,Z3805⟩,⟨⟨Z894,(R Z5278 u48 48),Z894,Z894⟩,⟨(R Z1735 u38 38),Z6224,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2829,Z7706,Z2829,Z2829⟩,(R (R (R Z4738 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R (R Z4838 u12 12) u38 38) u76 76) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1049,(R (R Z5490 u48 48) u117 117),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z6620,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4978 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1219,(R Z5649 u117 117),Z1219,Z1219⟩,⟨Z2274,Z6831,Z2274,Z2274⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R (R Z5153 u42 42) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6000,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u115 Z2649 115),(R Z7457 u95 95),(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3861⟩,⟨⟨Z913,(R Z5342 u42 42),Z913,Z913⟩,⟨(R Z1788 u51 51),Z6292,(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7801,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R (R Z4758 u12 12) u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4786 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R Z5380 u42 42),Z971,Z971⟩,⟨Z1831,Z6396,Z1831,Z1831⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4867 u12 12) u42 42) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1109,(R Z5530 u100 100),Z1109,Z1109⟩,⟨(R Z2077 u100 100),Z6708,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3319⟩,⟨⟨Z486,(R (R Z5041 u14 14) u48 48),Z486,Z486⟩,⟨(R u57 Z1253 57),(R Z5705 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2437,Z6872,Z2437,Z2437⟩,Z3613⟩,⟨⟨Z800,(R Z5212 u42 42),Z800,Z800⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨Z2685,Z7580,Z2685,Z2685⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4804 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z987 28),(R Z5427 u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6468,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6774,Z2177,Z2177⟩,Z3376⟩,⟨⟨(R Z543 u76 76),Z5088,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5771 u42 42) u48 48),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2512 57),Z7032,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩,⟨⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z6172,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7662,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4393 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4824 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,(R Z5455 u38 38),Z1019,Z1019⟩,⟨(R u7 Z1984 7),(R Z6572 u95 95),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z361 71),(R Z4952 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5618 u48 48),Z1198,Z1198⟩,⟨Z2230,(R Z6809 u95 95),Z2230,Z2230⟩,Z3469⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5123 u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1398 28),(R Z5870 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2602,(R Z7258 u95 95),Z2602,Z2602⟩,Z3826⟩,⟨⟨Z901,(R Z5297 u48 48),Z901,Z901⟩,⟨Z1755,Z6240,Z1755,Z1755⟩,⟨(R u115 Z2856 115),Z7711,(R u115 Z2856 115),(R u115 Z2856 115)⟩,(R (R (R Z4742 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1070 u69 69),(R Z5495 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),Z6640,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4985 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R (R (R Z5653 u38 38) u42 42) u100 100),Z1223,Z1223⟩,⟨(R Z2291 u76 76),Z6837,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3531⟩,⟨⟨(R u71 Z740 71),(R Z5175 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6016,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u115 Z2658 115),Z7470,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3875⟩,⟨⟨Z917,Z5350,Z917,Z917⟩,⟨(R u115 Z1803 115),Z6308,(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2908,Z7812,Z2908,Z2908⟩,(R (R (R Z4764 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4790 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z975 28),(R (R Z5399 u48 48) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1835,(R Z6416 u95 95),Z1835,Z1835⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4873 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R Z5550 u42 42),Z1121,Z1121⟩,⟨(R Z2082 u100 100),(R Z6722 u95 95),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3325⟩,⟨⟨(R Z490 u76 76),Z5060,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),(R (R (R Z5713 u38 38) u42 42) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2450 u109 109),Z6878,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3642⟩,⟨⟨(R Z809 u76 76),Z5221,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u28 Z1623 28),Z6104,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u115 Z2696 115),(R Z7598 u95 95),(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4810 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R Z5432 u38 38),Z997,Z997⟩,⟨Z1957,Z6484,Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4908 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5598 u38 38) u42 42),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),Z6793,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3385⟩,⟨⟨(R u45 Z618 45),(R Z5092 u42 42),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R u28 Z1346 28),(R (R Z5785 u42 42) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7202,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3763⟩,⟨⟨Z871,(R (R Z5258 u38 38) u42 42),Z871,Z871⟩,⟨(R u65 Z1701 65),Z6188,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),Z7669,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4828 u12 12) u42 42) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5466 u42 42) u48 48),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z6588 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u71 Z365 71),(R Z4963 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1206,Z5624,Z1206,Z1206⟩,⟨Z2238,Z6813,Z2238,Z2238⟩,Z3488⟩,⟨⟨Z705,(R (R Z5128 u42 42) u100 100),Z705,Z705⟩,⟨(R u28 Z1405 28),Z5964,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2610,(R Z7264 u95 95),Z2610,Z2610⟩,Z3830⟩,⟨⟨Z905,Z5312,Z905,Z905⟩,⟨(R Z1759 u100 100),(R Z6260 u95 95),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u115 Z2869 115),(R Z7771 u95 95),(R u115 Z2869 115),(R u115 Z2869 115)⟩,(R (R (R Z4750 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z4849 u12 12) u38 38) u42 42) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5509 u100 100),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2030,Z6656,Z2030,Z2030⟩,Z3211⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4995 u14 14) u48 48) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,(R (R Z5669 u42 42) u100 100),Z1227,Z1227⟩,⟨(R u46 (R u45 Z2297 45) 46),(R Z6851 u95 95),(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,Z3547⟩,⟨⟨(R Z754 u95 95),(R Z5188 u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1554,Z6036,Z1554,Z1554⟩,⟨(R u115 Z2663 115),(R Z7492 u95 95),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3883⟩,⟨⟨(R Z941 u51 51),(R Z5360 u100 100),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1819,Z6328,Z1819,Z1819⟩,⟨Z2916,Z7823,Z2916,Z2916⟩,(R (R Z4768 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4775 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z948,(R (R Z5369 u38 38) u117 117),Z948,Z948⟩,⟨Z1824,Z6348,Z1824,Z1824⟩,⟨(R Z2926 u128 128),Z7849,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z287,(R (R (R Z4857 u12 12) u38 38) u76 76),Z287,Z287⟩,⟨Z1088,(R Z5517 u117 117),Z1088,Z1088⟩,⟨Z2058,Z6676,Z2058,Z2058⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z5009 u14 14) u38 38),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1232,(R (R Z5691 u48 48) u100 100),Z1232,Z1232⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,Z3585⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z5198 u42 42),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1566,Z6056,Z1566,Z1566⟩,⟨Z2678,Z7514,Z2678,Z2678⟩,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4797 u12 12) u76 76),Z35,Z35⟩,⟨Z980,(R Z5414 u117 117),Z980,Z980⟩,⟨(R u45 Z1885 45),Z6436,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4886 u12 12) u48 48) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z5576,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6755 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨(R Z517 u12 12),Z5075,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5736 u38 38) u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2489,Z6955,Z2489,Z2489⟩,Z3651⟩,⟨⟨(R u65 Z840 65),Z5234,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6128,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2705,Z7607,Z2705,Z2705⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4815 u12 12) u38 38) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,(R Z5439 u117 117),Z1006,Z1006⟩,⟨(R Z1971 u110 110),Z6508,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4926 u14 14) u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R Z5608 u42 42),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6800,Z2207,Z2207⟩,Z3413⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5102,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5850 u48 48),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7223,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z888,(R (R Z5273 u42 42) u117 117),Z888,Z888⟩,⟨Z1715,Z6212,Z1715,Z1715⟩,⟨Z2825,(R Z7701 u95 95),Z2825,Z2825⟩,(R (R (R Z4735 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4835 u12 12) u76 76),Z164,Z164⟩,⟨Z1038,(R Z5472 u42 42),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z6608,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z4972 u14 14) u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1213,Z5642,Z1213,Z1213⟩,⟨Z2250,Z6825,Z2250,Z2250⟩,Z3503⟩,⟨⟨(R u7 Z719 7),(R Z5146 u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1416 28),Z5984,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u115 Z2643 115),(R Z7367 u95 95),(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3858⟩,⟨⟨Z910,Z5325,Z910,Z910⟩,⟨(R Z1764 u100 100),Z6280,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2888,(R Z7796 u95 95),Z2888,Z2888⟩,(R (R Z4755 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4782 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u115 Z961 115),(R (R Z5375 u42 42) u48 48),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1828,(R Z6368 u95 95),Z1828,Z1828⟩,(R u57 Z2939 57)⟩,⟨⟨Z292,(R (R (R (R Z4864 u12 12) u42 42) u76 76) u117 117),Z292,Z292⟩,⟨Z1105,(R Z5523 u100 100),Z1105,Z1105⟩,⟨Z2071,Z6696,Z2071,Z2071⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z483,(R (R (R Z5038 u14 14) u48 48) u117 117),Z483,Z483⟩,⟨(R u57 Z1239 57),(R Z5696 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2433,Z6865,Z2433,Z2433⟩,Z3596⟩,⟨⟨Z794,Z5206,Z794,Z794⟩,⟨Z1577,Z6076,Z1577,Z1577⟩,⟨Z2682,(R Z7569 u95 95),Z2682,Z2682⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z984 28),(R Z5420 u38 38),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6452,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4891 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5587 u38 38) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z6759,Z2164,Z2164⟩,Z3372⟩,⟨⟨Z538,(R Z5081 u48 48),Z538,Z538⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5758 u42 42),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6988,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3691⟩,⟨⟨(R u65 Z849 65),Z5238,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z6152,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z7632,Z2735,Z2735⟩,Z4367⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4820 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1015,(R (R Z5444 u42 42) u100 100),Z1015,Z1015⟩,⟨(R Z1976 u110 110),Z6524,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4941 u14 14) u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5614 u42 42),Z1193,Z1193⟩,⟨Z2220,Z6805,Z2220,Z2220⟩,Z3428⟩,⟨⟨Z680,(R Z5115 u100 100),Z680,Z680⟩,⟨(R Z1393 u95 95),(R Z5859 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2596,Z7240,Z2596,Z2596⟩,Z3806⟩,⟨⟨Z895,Z5283,Z895,Z895⟩,⟨Z1743,Z6228,Z1743,Z1743⟩,⟨Z2833,Z7707,Z2833,Z2833⟩,(R (R (R (R Z4739 u12 12) u14 14) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z4839 u12 12) u42 42) u76 76) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1051,(R Z5491 u48 48),Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z6628,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u1 Z398 1),(R (R Z4979 u14 14) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1220,Z5650,Z1220,Z1220⟩,⟨Z2280,Z6832,Z2280,Z2280⟩,Z3522⟩,⟨⟨(R u7 Z725 7),(R Z5156 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6004,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u115 Z2651 115),Z7461,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3862⟩,⟨⟨Z914,Z5343,Z914,Z914⟩,⟨(R Z1790 u51 51),Z6296,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7806,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4759 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z972 28),(R Z5381 u42 42),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1832,Z6400,Z1832,Z1832⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4869 u12 12) u48 48) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,(R Z5531 u100 100),Z1114,Z1114⟩,⟨(R Z2078 u100 100),Z6712,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3321⟩,⟨⟨(R Z487 u76 76),(R Z5045 u14 14),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1254 57),(R Z5706 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2444,Z6874,Z2444,Z2444⟩,Z3620⟩,⟨⟨Z804,(R Z5215 u48 48),Z804,Z804⟩,⟨(R u28 Z1611 28),Z6092,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2686,Z7581,Z2686,Z2686⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4806 u12 12) u48 48) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z988 28),Z5428,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1951,Z6472,Z1951,Z1951⟩,(R u121 Z2964 121)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z5595 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),Z6785,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3378⟩,⟨⟨(R Z544 u76 76),Z5089,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1339 u94 94),(R (R Z5772 u42 42) u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 (R u115 Z2535 115) 121),Z7168,(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3738⟩,⟨⟨(R u65 Z856 65),Z5246,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z6176,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7663,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4825 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1020 u92 92),(R (R Z5457 u38 38) u48 48),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1986 7),(R Z6576 u95 95),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u115 Z3055 115) 121)⟩,⟨⟨(R u71 Z362 71),(R Z4953 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,(R Z5621 u117 117),Z1200,Z1200⟩,⟨Z2233,Z6810,Z2233,Z2233⟩,Z3470⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5124,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1399 28),(R Z5871 u117 117),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2605,(R Z7259 u95 95),Z2605,Z2605⟩,Z3827⟩,⟨⟨Z902,(R Z5307 u117 117),Z902,Z902⟩,⟨Z1756,Z6244,Z1756,Z1756⟩,⟨(R u115 Z2857 115),Z7713,(R u115 Z2857 115),(R u115 Z2857 115)⟩,(R (R (R (R Z4744 u12 12) u14 14) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5498,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),Z6644,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4987 u14 14) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5663 u42 42) u100 100),Z1224,Z1224⟩,⟨(R (R Z2292 u76 76) u100 100),Z6838,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3534⟩,⟨⟨(R u71 Z742 71),(R Z5177 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6020,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u115 Z2660 115),Z7484,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3880⟩,⟨⟨Z922,(R (R Z5352 u38 38) u100 100),Z922,Z922⟩,⟨(R u115 Z1805 115),(R Z6316 u95 95),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2910,Z7813,Z2910,Z2910⟩,(R (R Z4765 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4792 u12 12) u48 48) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R Z5400 u48 48),Z976,Z976⟩,⟨Z1836,Z6420,Z1836,Z1836⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4874 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R Z5552 u48 48),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6750,Z2083,Z2083⟩,Z3326⟩,⟨⟨(R Z492 u76 76),(R Z5063 u42 42),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5715 u38 38) u42 42),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2451 u109 109),Z6879,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3644⟩,⟨⟨Z811,Z5222,Z811,Z811⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z6108,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u115 Z2697 115),(R Z7599 u95 95),(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4811 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z5433 u42 42),Z999,Z999⟩,⟨Z1962,Z6488,Z1962,Z1962⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z334,(R (R Z4914 u14 14) u48 48),Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5601 u38 38) u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),Z6794,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3386⟩,⟨⟨(R Z620 u14 14),Z5093,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u28 Z1347 28),(R (R Z5798 u48 48) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7206 u95 95),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3775⟩,⟨⟨Z877,(R Z5267 u38 38),Z877,Z877⟩,⟨(R u65 Z1703 65),Z6192,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z7680,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4562 u42 42) u48 48)⟩⟩,⟨⟨⟨Z141,(R (R Z4829 u12 12) u76 76),Z141,Z141⟩,⟨Z1025,(R Z5467 u42 42),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z6592 u95 95),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u71 Z366 71),(R Z4965 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1207,(R (R Z5634 u48 48) u117 117),Z1207,Z1207⟩,⟨Z2239,Z6816,Z2239,Z2239⟩,Z3489⟩,⟨⟨(R u7 Z707 7),(R Z5132 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1407 28),Z5968,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2611,Z7265,Z2611,Z2611⟩,Z3833⟩,⟨⟨Z906,Z5314,Z906,Z906⟩,⟨(R Z1760 u100 100),Z6264,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2875 u117 117),(R Z7772 u95 95),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4850 u12 12) u38 38) u76 76),Z247,Z247⟩,⟨Z1076,(R Z5510 u38 38),Z1076,Z1076⟩,⟨(R (R Z2052 u38 38) u48 48),Z6660,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3231⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4998 u14 14) u100 100) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,(R (R Z5670 u42 42) u100 100),Z1228,Z1228⟩,⟨(R u46 (R u45 Z2299 45) 46),(R Z6852 u95 95),(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,Z3550⟩,⟨⟨Z758,Z5190,Z758,Z758⟩,⟨Z1555,Z6040,Z1555,Z1555⟩,⟨(R u115 Z2664 115),Z7495,(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3884⟩,⟨⟨(R Z942 u51 51),(R Z5361 u100 100),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1820,Z6332,Z1820,Z1820⟩,⟨Z2917,Z7825,Z2917,Z2917⟩,(R (R Z4769 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4777 u12 12) u48 48) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u115 Z950 115),(R Z5371 u38 38),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1825,Z6352,Z1825,Z1825⟩,(R Z2928 u128 128)⟩,⟨⟨Z288,(R (R (R Z4859 u12 12) u42 42) u76 76),Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),Z5518,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2059,Z6680,Z2059,Z2059⟩,(R Z3258 u128 128)⟩,⟨⟨Z472,(R (R Z5010 u14 14) u38 38),Z472,Z472⟩,⟨Z1233,(R (R Z5692 u48 48) u100 100),Z1233,Z1233⟩,⟨(R u45 Z2413 45),Z6861,(R u45 Z2413 45),(R u45 Z2413 45)⟩,Z3589⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),Z5199,(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨Z1568,Z6060,Z1568,Z1568⟩,⟨Z2679,Z7515,Z2679,Z2679⟩,(R (R Z3985 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4798 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z981 28),Z5415,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u45 Z1888 45),Z6440,(R u45 Z1888 45),(R u45 Z1888 45)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4887 u12 12) u48 48) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5581 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3353⟩,⟨⟨(R Z518 u12 12),(R Z5076 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5737 u38 38) u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2498,Z6974,Z2498,Z2498⟩,Z3668⟩,⟨⟨(R u65 Z843 65),(R Z5235 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z6136 u95 95),Z1659,Z1659⟩,⟨Z2707,Z7613,Z2707,Z2707⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4816 u12 12) u42 42) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,Z5440,Z1008,Z1008⟩,⟨(R Z1972 u110 110),Z6512,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4933 u14 14) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R Z5610 u42 42) u48 48),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,Z6801,Z2210,Z2210⟩,Z3422⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5105 u42 42),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5852 u48 48),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7226,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨Z891,(R Z5274 u42 42),Z891,Z891⟩,⟨Z1728,Z6216,Z1728,Z1728⟩,⟨Z2827,(R Z7702 u95 95),Z2827,Z2827⟩,(R (R (R Z4736 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4836 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1044,(R Z5474 u48 48),Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z6612,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3118 u128 128)⟩,⟨⟨Z387,(R (R Z4975 u14 14) u117 117),Z387,Z387⟩,⟨Z1215,(R Z5647 u117 117),Z1215,Z1215⟩,⟨Z2269,Z6827,Z2269,Z2269⟩,Z3505⟩,⟨⟨(R u7 Z720 7),(R Z5148 u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5988,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u115 Z2645 115),Z7393,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3859⟩,⟨⟨Z911,(R Z5336 u117 117),Z911,Z911⟩,⟨Z1765,Z6284,Z1765,Z1765⟩,⟨Z2897,Z7798,Z2897,Z2897⟩,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4784 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R Z5378 u42 42) u117 117),Z964,Z964⟩,⟨Z1829,Z6380,Z1829,Z1829⟩,(R u57 Z2941 57)⟩,⟨⟨Z293,(R (R (R Z4865 u12 12) u42 42) u76 76),Z293,Z293⟩,⟨Z1106,(R (R Z5528 u100 100) u117 117),Z1106,Z1106⟩,⟨Z2072,Z6700,Z2072,Z2072⟩,Z3317⟩,⟨⟨Z484,(R (R Z5039 u14 14) u48 48),Z484,Z484⟩,⟨(R u57 Z1242 57),(R (R Z5702 u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2434,Z6867,Z2434,Z2434⟩,Z3609⟩,⟨⟨Z798,Z5208,Z798,Z798⟩,⟨Z1578,Z6080,Z1578,Z1578⟩,⟨Z2683,Z7576,Z2683,Z2683⟩,(R (R (R Z4022 u12 12) u48 48) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4802 u12 12) u38 38) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z985 28),Z5422,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6460 u95 95),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4892 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5588 u42 42) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z6763,Z2166,Z2166⟩,Z3373⟩,⟨⟨(R Z540 u76 76),Z5085,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1322,(R (R Z5768 u42 42) u48 48),Z1322,Z1322⟩,⟨(R (R Z2506 u110 110) u128 128),Z7011,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3696⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6160,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7639,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4369⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5447 u48 48) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1977,Z6528,Z1977,Z1977⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4942 u14 14) u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1195,(R Z5615 u42 42),Z1195,Z1195⟩,⟨Z2222,Z6806,Z2222,Z2222⟩,Z3443⟩,⟨⟨Z683,(R Z5117 u42 42),Z683,Z683⟩,⟨(R u28 Z1395 28),Z5860,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2598,Z7241,Z2598,Z2598⟩,Z3823⟩,⟨⟨Z897,Z5284,Z897,Z897⟩,⟨Z1744,Z6232,Z1744,Z1744⟩,⟨Z2839,Z7708,Z2839,Z2839⟩,(R (R (R (R Z4740 u12 12) u14 14) u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R (R Z4842 u12 12) u48 48) u76 76) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1054,(R Z5492 u48 48),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4982 u14 14),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1221,Z5651,Z1221,Z1221⟩,⟨(R Z2289 u100 100),Z6834,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R Z5158 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6008,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u115 Z2655 115),Z7463,(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3866⟩,⟨⟨Z915,(R Z5345 u48 48),Z915,Z915⟩,⟨(R Z1791 u51 51),Z6300,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7808,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4761 u12 12) u48 48) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4788 u12 12) u38 38) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z5387,Z973,Z973⟩,⟨Z1833,Z6404,Z1833,Z1833⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z297 u69 69),(R (R Z4870 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1115,(R (R Z5538 u38 38) u117 117),Z1115,Z1115⟩,⟨(R Z2079 u100 100),Z6717,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3322⟩,⟨⟨(R Z488 u76 76),(R (R Z5051 u14 14) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1265 121),(R Z5707 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2448 u109 109),Z6876,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3632⟩,⟨⟨(R Z805 u76 76),Z5216,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u28 Z1612 28),Z6096,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u115 Z2693 115),Z7583,(R u115 Z2693 115),(R u115 Z2693 115)⟩,Z4197⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4807 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,Z5430,Z989,Z989⟩,⟨Z1953,Z6476,Z1953,Z1953⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4901 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z5596 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z6786,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3382⟩,⟨⟨Z599,(R Z5090 u100 100),Z599,Z599⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5773 u42 42) u48 48),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u121 Z2541 121),(R Z7179 u95 95),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨Z859,(R (R Z5248 u42 42) u100 100),Z859,Z859⟩,⟨(R u65 Z1698 65),Z6180,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),Z7665,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5463 u38 38),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1987 7),(R Z6580 u95 95),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4955 u14 14) u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,Z5622,Z1203,Z1203⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,Z3471⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5125,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1401 28),Z5956,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2607,(R Z7261 u95 95),Z2607,Z2607⟩,Z3828⟩,⟨⟨Z903,(R Z5309 u117 117),Z903,Z903⟩,⟨Z1757,Z6248,Z1757,Z1757⟩,⟨(R u115 Z2858 115),Z7714,(R u115 Z2858 115),(R u115 Z2858 115)⟩,(R (R (R Z4745 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5505 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),Z6648,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z424 65),(R Z4990 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1225,(R (R (R Z5665 u42 42) u48 48) u100 100),Z1225,Z1225⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6848 u95 95),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3545⟩,⟨⟨(R u71 Z746 71),Z5180,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6024,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u115 Z2661 115),Z7489,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3881⟩,⟨⟨Z938,(R (R Z5353 u42 42) u100 100),Z938,Z938⟩,⟨(R u115 Z1808 115),Z6320,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2911,Z7814,Z2911,Z2911⟩,(R (R Z4766 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4793 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R Z5401 u48 48),Z977,Z977⟩,⟨Z1837,Z6424,Z1837,Z1837⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z308 7),(R (R Z4875 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),Z5558,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6751,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,Z3328⟩,⟨⟨Z493,(R Z5069 u117 117),Z493,Z493⟩,⟨(R u121 Z1274 121),(R (R Z5718 u38 38) u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2453 u109 109),Z6880,(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3645⟩,⟨⟨(R u1 Z814 1),(R Z5223 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6112,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2699 115),(R Z7601 u95 95),(R u115 Z2699 115),(R u115 Z2699 115)⟩,(R Z4274 u42 42)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4812 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z5434,Z1000,Z1000⟩,⟨Z1963,Z6492,Z1963,Z1963⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R Z4922 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R (R Z5604 u38 38) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,Z3388⟩,⟨⟨Z628,(R Z5095 u48 48),Z628,Z628⟩,⟨(R u28 Z1349 28),(R Z5800 u48 48),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2560,Z7215,Z2560,Z2560⟩,Z3776⟩,⟨⟨Z879,(R Z5268 u42 42),Z879,Z879⟩,⟨(R u65 Z1704 65),(R Z6200 u95 95),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z7682,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4595 u48 48)⟩⟩,⟨⟨⟨Z160,(R (R (R Z4831 u12 12) u48 48) u76 76),Z160,Z160⟩,⟨Z1027,(R (R Z5469 u42 42) u117 117),Z1027,Z1027⟩,⟨(R u7 Z1995 7),(R Z6596 u95 95),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z367 71),(R Z4966 u14 14),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1209,(R Z5635 u48 48),Z1209,Z1209⟩,⟨Z2240,Z6817,Z2240,Z2240⟩,Z3498⟩,⟨⟨(R u7 Z710 7),(R Z5135 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1409 28),Z5972,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2612,Z7267,Z2612,Z2612⟩,Z3835⟩,⟨⟨Z907,(R Z5317 u42 42),Z907,Z907⟩,⟨(R Z1761 u100 100),Z6268,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2878,(R Z7777 u95 95),Z2878,Z2878⟩,(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R (R Z4852 u12 12) u38 38) u48 48) u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,(R Z5511 u42 42),Z1077,Z1077⟩,⟨(R Z2053 u38 38),Z6664,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5000 u14 14) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1229,(R (R Z5671 u42 42) u100 100),Z1229,Z1229⟩,⟨(R u46 (R u45 Z2304 45) 46),Z6856,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,Z3564⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5193,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1557,Z6044,Z1557,Z1557⟩,⟨(R u115 Z2665 115),Z7499,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3885⟩,⟨⟨(R Z943 u51 51),(R (R Z5363 u38 38) u42 42),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1821,Z6336,Z1821,Z1821⟩,⟨Z2920,Z7828,Z2920,Z2920⟩,(R (R Z4771 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35595 ok35595)
