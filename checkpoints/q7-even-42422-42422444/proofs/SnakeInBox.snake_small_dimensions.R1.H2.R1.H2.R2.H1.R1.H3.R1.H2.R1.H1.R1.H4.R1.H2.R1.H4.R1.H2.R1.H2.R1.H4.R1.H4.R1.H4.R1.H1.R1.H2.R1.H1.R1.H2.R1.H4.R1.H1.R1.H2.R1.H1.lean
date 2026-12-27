import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s27555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98965375615028) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8855256905078282829868) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588483047582) (lf 14362280022) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16175161575)) (node (node (lf 1400971) (lf 6346436651858344083484) (lf 1400971) (lf 1400971)) (node (lf 128104984289447) (lf 131953475846196) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 1008923972329013334) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575)) (node (node (lf 10134659219) (lf 123155772080156) (lf 10134659219) (lf 10134659219)) (node (lf 1433771) (lf 139650191573046) (lf 1433771) (lf 1433771)) (node (lf 103367511432038939215151126) (lf 1103478675795738646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3522861)) (node (node (lf 18143888236565) (lf 819747496795750440) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841239) (lf 12885721152) (lf 105015642841239) (lf 105015642841239)) (node (lf 1013431976446263456) (lf 7969741112153366380552) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473779))) (node (node (node (lf 1597579) (lf 105562445086784) (lf 1597579) (lf 1597579)) (node (lf 99517145063587) (lf 918828887621337132) (lf 99517145063587) (lf 99517145063587)) (node (lf 5033730115) (lf 15704457322) (lf 5033730115) (lf 5033730115)) (lf 1144046262452797646)) (node (node (lf 7526974222789667537028) (lf 94568469331996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816082665643) (lf 1080962874132299828) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1144037459111116896) (lf 5436465223) (lf 5436465223)) (lf 210015244697662)) (node (node (lf 12147925139) (lf 1008892084881096732) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 963870383869182006) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526963769431) (lf 1103475378200330276) (lf 66526963769431) (lf 66526963769431)) (lf 3391803)) (node (node (lf 1302559) (lf 7896071247040891846696) (lf 1302559) (lf 1302559)) (node (lf 8120705077) (lf 1053947873035190336) (lf 8120705077) (lf 8120705077)) (node (lf 1603336999258325028) (lf 7969786150348663422988) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 1138808) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774371) (lf 1144008871808794668) (lf 127004935774371) (lf 127004935774371)) (node (lf 112163408068740) (lf 112158239916108) (lf 112163408068740) (lf 112163408068740)) (lf 16174948529)) (node (node (lf 1433735) (lf 810733702887145500) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 1080962874132430900) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078771728) (lf 1103489669972656136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3178765)) (node (node (lf 14429905047) (lf 9371954881531346681884) (lf 14429905047) (lf 14429905047)) (node (lf 8855301943827497287824) (lf 864793389747929146) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 696349) (lf 1103478677137915946) (lf 696349) (lf 696349)) (lf 3244363)) (node (node (lf 14966579355) (lf 8265060171711282511912) (lf 14966579355) (lf 14966579355)) (node (lf 104466155454618) (lf 9371954901322555981888) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076843046387410583718) (lf 8560262112390119358490) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1053928084040663068))) (node (node (node (lf 1630343) (lf 139647037456468) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 7527136372163099492404) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575865442438) (lf 1144037459110920276) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023635)) (node (node (lf 5436219409) (lf 837755299309240348) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 7896071254737473241142) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430134419) (lf 1103490769752735756) (lf 14430134419) (lf 14430134419)) (lf 3244321)) (node (node (lf 118757994446996) (lf 774711502937882664) (lf 118757994446996) (lf 118757994446996)) (node (lf 3557187621) (lf 1080966172667183162) (lf 3557187621) (lf 3557187621)) (node (lf 17114587343) (lf 1103500669115629636) (lf 17114587343) (lf 17114587343)) (lf 3424615)) (node (node (lf 10805813393) (lf 1144006672785375272) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372719) (lf 131955086458956) (lf 106115691372719) (lf 106115691372719)) (node (lf 1925227) (lf 7969786164642314584102) (lf 1925227) (lf 1925227)) (lf 11543830572)))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8264979109117012951084) (lf 15235080355) (lf 15235080355)) (node (lf 4362592289) (lf 128657893703776) (lf 4362592289) (lf 4362592289)) (lf 17114734823)) (node (node (lf 81000833945388945089052676) (lf 92369446043676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104447385737) (lf 7896125296833490157620) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724082829) (lf 8634112172065223917654) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975)) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 918834387595395126) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 1103469879971020826) (lf 118211661586583) (lf 118211661586583)) (lf 3309873)) (node (node (lf 18143888187405) (lf 8633895973994342301736) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 139650862661696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7181475939) (lf 8560172030501967134728) (lf 7181475939) (lf 7181475939)) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 105562445217856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 94564711563308) (lf 99517145063557) (lf 99517145063557)) (node (lf 14161584323) (lf 17046683768) (lf 14161584323) (lf 14161584323)) (lf 1144046262184165550)) (node (node (lf 385055) (lf 8855211860285916020764) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 963869283015376948) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 1080992561483350122) (lf 14027448519) (lf 14027448519)) (lf 140204243140798)) (node (node (lf 12147925125) (lf 1080949679992766492) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833321) (lf 8855446061760190873654) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967005339) (lf 1103490771363348516) (lf 14967005339) (lf 14967005339)) (lf 3350935)) (node (node (lf 6375612447) (lf 864783495485456424) (lf 6375612447) (lf 6375612447)) (node (lf 1405189058732671016) (lf 8265105220901695832128) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 13208400238713586335814) (lf 6051225691885624573972) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 864776899422322716))) (node (node (node (lf 11074117765) (lf 117656804573268) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 819754093865517108) (lf 127005875298467) (lf 127005875298467)) (node (lf 13691822212) (lf 1008923970718318676) (lf 13691822212) (lf 13691822212)) (lf 132506789224625)) (node (node (lf 1695919) (lf 7527091322972686172188) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458380) (lf 8855491096656953032756) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132506252353741) (lf 1103500665089097736) (lf 132506252353741) (lf 132506252353741)) (lf 3211535)) (node (node (lf 10805764245) (lf 85769960849436) (lf 10805764245) (lf 10805764245)) (node (lf 3959857203) (lf 117660227125306) (lf 3959857203) (lf 3959857203)) (node (lf 15101321431) (lf 1103500667370799146) (lf 15101321431) (lf 15101321431)) (lf 3391829)) (node (node (lf 1318945) (lf 92365688307752) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1144019866924908608) (lf 1564735) (lf 1564735)) (node (lf 57731273498665) (lf 8560172043696106668064) (lf 57731273498665) (lf 57731273498665)) (lf 774711504212951080))) (node (node (node (lf 9740061023700435124228) (lf 117656804851798) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670245) (lf 864790091213045812) (lf 3288670245) (lf 3288670245)) (node (lf 12175328511995280900106) (lf 8053882964) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1728691)) (node (node (lf 14026940557) (lf 7527136358968959959068) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8855301946572114755638) (lf 3288719403) (lf 3288719403)) (node (lf 5704933445) (lf 1103503963892465676) (lf 5704933445) (lf 5704933445)) (lf 3162407)) (node (node (lf 1269787) (lf 7527082322370501181480) (lf 1269787) (lf 1269787)) (node (lf 134152566751396) (lf 8855401027962940342330) (lf 134152566751396) (lf 134152566751396)) (node (lf 9371954918370892693662) (lf 1103496271471706186) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3441003)) (node (node (lf 123705863938193) (lf 9372026945722454507560) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200686117023) (lf 15033172052) (lf 140200686117023) (lf 140200686117023)) (node (lf 130307900334283) (lf 7969786166841337839658) (lf 130307900334283) (lf 130307900334283)) (lf 819754097288069172)))) (node (node (node (node (lf 1204357) (lf 100064618807350) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 8633941012189639344172) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 15435874404) (lf 106115691323553) (lf 106115691323553)) (lf 17114734767)) (node (node (lf 95118293082253) (lf 8264898035527627112476) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044928033423917192) (lf 8855355988668131672116) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 123153356193888) (lf 130305886822541) (lf 130305886822541)) (lf 8121147497)) (node (node (lf 7748434236364146507923) (lf 8265060165114212745244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 1035927976699134006) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 1103475377931894816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473717)) (node (node (lf 88521223397517) (lf 7084387486198430908456) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653868811560468630) (lf 8486421113790339317824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 1106004) (lf 2483101701) (lf 2483101701)) (node (lf 810740302977712260) (lf 1144008871808499756) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15235342531) (lf 1053954470104957004) (lf 15235342531) (lf 15235342531)) (lf 202317723664464)) (node (node (lf 1187975) (lf 7084360458003596869660) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 963869284357554228) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 1103464381204840456) (lf 14966972619) (lf 14966972619)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 963856088875843612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751733905) (lf 100063612010550) (lf 106114751733905) (lf 106114751733905)) (node (lf 14899888282) (lf 1103503965503078436) (lf 14899888282) (lf 14899888282)) (lf 3195205)) (node (node (lf 4228112407) (lf 117659019165736) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629402) (lf 8855401031261475225664) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375)) (lf 85770967351324))) (node (node (node (lf 13221798021) (lf 9060515924) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707362447494) (lf 8633895980591412068404) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12027736550504384708614) (lf 1080981565829988436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 811091)) (node (node (lf 2214731789) (lf 819740900799725596) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 9372026952319524274228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 1103464381473275916) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211543)) (node (node (lf 14563942551) (lf 1053928082765594652) (lf 14563942551) (lf 14563942551)) (node (lf 12148170915) (lf 128655343566906) (lf 12148170915) (lf 12148170915)) (node (lf 123710025162959) (lf 1103492971191943216) (lf 123710025162959) (lf 123710025162959)) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 1144006672785244200) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 34638576148527) (lf 9371999937318829768768) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227497) (lf 6494001601647080685604) (lf 62129454227497) (lf 62129454227497)) (lf 864783496760524840))) (node (node (node (lf 11342585993) (lf 123154362990688) (lf 11342585993) (lf 11342585993)) (node (lf 57727112224777) (lf 9371810779537410097204) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980291) (lf 126451891093588) (lf 13758980291) (lf 13758980291)) (lf 8523817079)) (node (node (lf 11879587985) (lf 864776897073512476) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 12214501430) (lf 4228243499) (lf 4228243499)) (node (lf 5704818709) (lf 1103478675661520916) (lf 5704818709) (lf 5704818709)) (lf 3309863)) (node (node (lf 10671595675) (lf 810740298614734888) (lf 10671595675) (lf 10671595675)) (node (lf 1499191) (lf 9371954898024021098554) (lf 1499191) (lf 1499191)) (node (lf 53332287299617) (lf 1103503968992739416) (lf 53332287299617) (lf 53332287299617)) (lf 3375473)) (node (node (lf 15101075617) (lf 810742496564248620) (lf 15101075617) (lf 15101075617)) (node (lf 140200551866543) (lf 16107044948) (lf 140200551866543) (lf 140200551866543)) (node (lf 1062978719843958954) (lf 8560262132181328658494) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 12080734260)))) (node (node (node (node (lf 1335431) (lf 1080966174479351866) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624206496) (lf 128658296356966) (lf 106115624206496) (lf 106115624206496)) (lf 17114685647)) (node (node (lf 112710479093893) (lf 6641602571436743295004) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831877675) (lf 1008905279020630068) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1053965466160939104) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007277)) (node (node (lf 46732801187861) (lf 8855355975473992138780) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 1144014369366638646) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1103500666699710496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227961)) (node (node (lf 87971467575444) (lf 9371783751342576058408) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362526761) (lf 963875879145603136) (lf 4362526761) (lf 4362526761)) (node (lf 57731139018789) (lf 7969732107153134878732) (lf 57731139018789) (lf 57731139018789)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 15033524320) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 9371954890327439704108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 963882478497087564) (lf 1613893) (lf 1613893)) (lf 16175177937)) (node (node (lf 1302667) (lf 7896017197248293535772) (lf 1302667) (lf 1302667)) (node (lf 8633913990596238000266) (lf 8634085131775761973300) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1827023) (lf 1103473177297993736) (lf 1827023) (lf 1827023)) (lf 3227913)) (node (node (lf 12282159251) (lf 8486511165991677591580) (lf 12282159251) (lf 12282159251)) (node (lf 7084346957107568115856) (lf 9372026953419035902006) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 794709) (lf 1103486373450989606) (lf 794709) (lf 794709)) (lf 3293511)) (node (node (lf 12819112095) (lf 131952670539816) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276699) (lf 8486511185782886891584) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007335) (lf 8560262110191096102934) (lf 15504007335) (lf 15504007335)) (lf 1008892087766876188))) (node (node (node (lf 581639) (lf 128651921014868) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 102266661453876) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 1035951066443415636) (lf 127008023109831) (lf 127008023109831)) (lf 2007267)) (node (node (lf 3288473609) (lf 7084387479601361141788) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577765) (lf 837769592960401462) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1103473177566429196) (lf 1728595) (lf 1728595)) (lf 3326231)) (node (node (lf 14563844233) (lf 6715389554328785485864) (lf 14563844233) (lf 14563844233)) (node (lf 12282388627) (lf 918836586618650682) (lf 12282388627) (lf 12282388627)) (node (lf 140202833862815) (lf 1103492972131467326) (lf 140202833862815) (lf 140202833862815)) (lf 3424613)) (node (node (lf 123705863954589) (lf 1008898683561574440) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691405495) (lf 117661435084876) (lf 106115691405495) (lf 106115691405495)) (node (lf 16108036326) (lf 7969786163542802956324) (lf 16108036326) (lf 16108036326)) (lf 92368305684520))) (node (node (node (lf 352267) (lf 9329115236) (lf 352267) (lf 352267)) (node (lf 97318121824421) (lf 123157382692916) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 131949449314388) (lf 15772278987) (lf 15772278987)) (lf 8523800679)) (node (node (lf 1204243) (lf 9371810766343270563868) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 126456051843126) (lf 12819243183) (lf 12819243183)) (node (lf 52232775721031) (lf 1103496267847827476) (lf 52232775721031) (lf 52232775721031)) (lf 3375405)) (node (node (lf 12550660251) (lf 9371756729744811786280) (lf 12550660251) (lf 12550660251)) (node (lf 4228309015) (lf 112163071557696) (lf 4228309015) (lf 4228309015)) (node (lf 123709622460577) (lf 6125057697579801018376) (lf 123709622460577) (lf 123709622460577)) (lf 3482023)) (node (node (lf 2885984291) (lf 100067101294636) (lf 2885984291) (lf 2885984291)) (node (lf 7084410014100092207262) (lf 14362116182) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16175177933) (lf 98965107015732))))) (node (node (node (node (node (lf 286725) (lf 1144013270459334708) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 9371765739143089799212) (lf 15235063971) (lf 15235063971)) (node (lf 9371806279240076607646) (lf 139652339056726) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114734827)) (node (node (lf 1663115) (lf 6641584557038233780252) (lf 1663115) (lf 1663115)) (node (lf 128104447402121) (lf 12080578612) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 9371954913417183887446) (lf 42336231399437) (lf 42336231399437)) (lf 17114783975)) (node (node (lf 10403094675) (lf 10469802012) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 918834385179476022) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 1103486372377247766) (lf 135804653084887) (lf 135804653084887)) (lf 3178801)) (node (node (lf 18143888236557) (lf 7896026211044618059816) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 126456722931776) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709555343520) (lf 8560036922513145774088) (lf 123709555343520) (lf 123709555343520)) (lf 3539315))) (node (node (node (lf 1335443) (lf 963875882433953856) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 8265060173910305767468) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033746499) (lf 139653681234026) (lf 5033746499) (lf 5033746499)) (lf 1144046262452797614)) (node (node (lf 7527046280383705464964) (lf 7527046286976412385308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 98964100251700) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 126451891093604) (lf 6376005711) (lf 6376005711)) (lf 1720444884563509310)) (node (node (lf 99516339626131) (lf 85768618541084) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 1008906378800791606) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 1103478676735262756) (lf 66526963769429) (lf 66526963769429)) (lf 3473723)) (node (node (lf 2214846491) (lf 8265006128515753967656) (lf 2214846491) (lf 2214846491)) (node (lf 8120606761) (lf 1080969471202066496) (lf 8120606761) (lf 8120606761)) (node (lf 1603338648727093284) (lf 8560081960708442816524) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 17046757502) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 7084369478396991160372) (lf 100617059377319) (lf 100617059377319)) (node (lf 112163408068740) (lf 1035940072535146572) (lf 112163408068740) (lf 112163408068740)) (lf 132507057856721)) (node (node (lf 1695879) (lf 9371756723147742019612) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 98964100382772) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1103490769484300296) (lf 123709085573325) (lf 123709085573325)) (lf 3195149)) (node (node (lf 118209782145171) (lf 1035913683048103964) (lf 118209782145171) (lf 118209782145171)) (node (lf 8855301943827363070096) (lf 8633941019886220738618) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 630813) (lf 1103490771766001706) (lf 630813) (lf 630813)) (lf 3178833)) (node (node (lf 12819095703) (lf 918826691014000680) (lf 12819095703) (lf 12819095703)) (node (lf 104466155389082) (lf 1053947873035321408) (lf 104466155389082) (lf 104466155389082)) (node (lf 1908841) (lf 8560027928508030550048) (lf 1908841) (lf 1908841)) (lf 1080949681804935196))) (node (node (node (lf 1122313) (lf 139647305891924) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 864790090139303988) (lf 2751782921) (lf 2751782921)) (node (lf 8486466157489704943750) (lf 126450683117652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023603)) (node (node (lf 9731940489) (lf 8633913981795782049820) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 8265006136212335362102) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 1103492968776024076) (lf 1728707) (lf 1728707)) (lf 3277089)) (node (node (lf 118757323341960) (lf 6715425583125804515368) (lf 118757323341960) (lf 118757323341960)) (node (lf 3557072917) (lf 102262635135034) (lf 3557072917) (lf 3557072917)) (node (lf 17114587295) (lf 1103509465208782916) (lf 17114587295) (lf 17114587295)) (lf 3457383)) (node (node (lf 12953329821) (lf 8855473075661373751336) (lf 12953329821) (lf 12953329821)) (node (lf 106115691372703) (lf 13691191372) (lf 106115691372703) (lf 106115691372703)) (node (lf 199018786078794) (lf 8560081975002093977638) (lf 199018786078794) (lf 199018786078794)) (lf 94567060373548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618512438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 131956428636256) (lf 35738356162593) (lf 35738356162593)) (lf 16175128783)) (node (node (lf 81000834017446539126980612) (lf 7527028272577902870556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289417) (lf 8265060178308352278580) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713566560397) (lf 9371981935014948159574) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943)) (node (node (lf 14161207443) (lf 10469965852) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 963870381587464246) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 1103472078994309146) (lf 122609976533143) (lf 122609976533143)) (lf 3375413)) (node (node (lf 2214830101) (lf 8855256902879259574312) (lf 2214830101) (lf 2214830101)) (node (lf 1107989974220161174) (lf 918839882737614912) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181492323) (lf 8560262102494514708488) (lf 7181492323) (lf 7181492323)) (lf 3424633))) (node (node (node (lf 1089541) (lf 1053947875249963072) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 1035922479140995116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15235326147) (lf 1008918473160163404) (lf 15235326147) (lf 15235326147)) (lf 1144042963649282222)) (node (node (lf 647199) (lf 774704905868115996) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 8486466143189543338036) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 1144046255204139120) (lf 14966989007) (lf 14966989007)) (lf 3187075)) (node (node (lf 99516339626117) (lf 85769960718364) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 1008906380142968886) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966939803) (lf 1103492970386636836) (lf 14966939803) (lf 14966939803)) (lf 3473729)) (node (node (lf 2080595991) (lf 9371810772940340330536) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 963875880085143616) (lf 1531963) (lf 1531963)) (node (lf 13208400238713586335782) (lf 6272586620770541846548) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 864776899690758172))) (node (node (node (lf 13221601413) (lf 117657073008724) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 7896026217641687826484) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 117654455763028) (lf 1630279) (lf 1630279)) (lf 1085497268139327664)) (node (node (lf 7600842271574581133446) (lf 819740899725983772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351104630041640972) (lf 1053941276905127988) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085556881) (lf 1103503963624030216) (lf 123709085556881) (lf 123709085556881)) (lf 3326223)) (node (node (lf 10134659209) (lf 1144000075715608604) (lf 10134659209) (lf 10134659209)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (node (lf 15101321423) (lf 1103509463463952426) (lf 15101321423) (lf 15101321423)) (lf 3359063)) (node (node (lf 35736342749213) (lf 1053934678895657000) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244535) (lf 8634112159970596012096) (lf 35738356244535) (lf 35738356244535)) (node (lf 66528037642343) (lf 8560181050895361425440) (lf 66528037642343) (lf 66528037642343)) (lf 810740300963545128))) (node (node (node (lf 1188972292462395396) (lf 1144031962157006934) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26940786647049) (lf 8633941016587685855284) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 139646433263700) (lf 113813212455107) (lf 113813212455107)) (lf 1108019663920054450)) (node (node (lf 10805715081) (lf 864776895999770652) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 864791192066850870) (lf 3288719399) (lf 3288719399)) (node (lf 5973385285) (lf 1103509461450686476) (lf 5973385285) (lf 5973385285)) (lf 3211559)) (node (node (lf 85231410240267290920763402) (lf 810740297540993064) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 134152566751380) (lf 963872582892437562) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 1103509465611436106) (lf 1843297) (lf 1843297)) (lf 3457387)) (node (node (lf 123708011454621) (lf 1144006672785539112) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911309487) (lf 819284) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442827) (lf 8560081977201117233194) (lf 15772442827) (lf 15772442827)) (lf 864790093561856052)))) (node (node (node (node (lf 1335429) (lf 1144014369970962486) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 864785694508711980) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624206496) (lf 16107044964) (lf 106115624206496) (lf 106115624206496)) (lf 17114685671)) (node (node (lf 112710479126669) (lf 756690506016423964) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044931881915957384) (lf 918833288083767348) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062963875027697860) (lf 1144037459110953056) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147481)) (node (node (lf 1220629) (lf 918820092602056732) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 1053942375477051446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 1103489671583268896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522869)) (node (node (lf 86322065875085) (lf 837761895305265192) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362526773) (lf 8633995066380284166208) (lf 4362526773) (lf 4362526773)) (node (lf 15772442819) (lf 6272586616372495335436) (lf 15772442819) (lf 15772442819)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1138772) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 8855401020266358947884) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14161633475) (lf 1080976068271833164) (lf 14161633475) (lf 14161633475)) (lf 202317723664432)) (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 9371909858729212428340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695947) (lf 1103466580228128776) (lf 1695947) (lf 1695947)) (lf 3482023)) (node (node (lf 10256777031044682629126) (lf 8486466129995403804700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607913) (lf 1144014369366769718) (lf 132504104607913) (lf 132504104607913)) (node (lf 14899822746) (lf 1103509463061299236) (lf 14899822746) (lf 14899822746)) (lf 3162439)) (node (node (lf 6375596055) (lf 123156577386536) (lf 6375596055) (lf 6375596055)) (node (lf 1414162721943142426) (lf 963875881427320896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15638257863) (lf 8560262109091584475156) (lf 15638257863) (lf 15638257863)) (lf 85771235786780))) (node (node (node (lf 73735) (lf 9328951380) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504854511622) (lf 117655797940308) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 811059)) (node (node (lf 3288473613) (lf 8855256896282189807644) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577771) (lf 1144013269855305780) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080978823360118928) (lf 1103466580496564236) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227927)) (node (node (lf 14563860617) (lf 9371999917527620468764) (lf 14563860617) (lf 14563860617)) (node (lf 12148170899) (lf 131953878499386) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862871) (lf 1103496269726875696) (lf 140202833862871) (lf 140202833862871)) (lf 3514795)) (node (node (lf 10625756967207516209168) (lf 8265105207707556298792) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823216705591) (lf 1080969471739166784) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738601) (lf 8560036937906308562980) (lf 66527500738601) (lf 66527500738601)) (lf 11275395112))) (node (node (node (lf 756683911430455428) (lf 123154631426144) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670217) (lf 112162266251316) (lf 3288670217) (lf 3288670217)) (node (lf 129206375243971) (lf 1144040757645852756) (lf 129206375243971) (lf 129206375243971)) (lf 8121147495)) (node (node (lf 14027071633) (lf 8486367050803601473564) (lf 14027071633) (lf 14027071633)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (node (lf 12544182333624451366932) (lf 1103486372243030036) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3326247)) (node (node (lf 102814874558611) (lf 8633886966795087544360) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309043) (lf 102262635266106) (lf 4228309043) (lf 4228309043)) (node (lf 123710025179345) (lf 1103509466550960216) (lf 123710025179345) (lf 123710025179345)) (lf 3408241)) (node (node (lf 123708011454609) (lf 8264952087519248678956) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866527) (lf 983124) (lf 140200551866527) (lf 140200551866527)) (node (lf 16175177963) (lf 8560262135479863541828) (lf 16175177963) (lf 16175177963)) (lf 98965106884660)))) (node (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 123156845821996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953452704) (lf 131956831289446) (lf 12953452704) (lf 12953452704)) (lf 17114685615)) (node (node (lf 112711552835717) (lf 6715389547731715719196) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 98962758074420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 9371999954911015813216) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1999084)) (node (node (lf 46732801122309) (lf 918820093944234012) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751783085) (lf 8265105215404137693238) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1103503965234642976) (lf 1777753) (lf 1777753)) (lf 3277113)) (node (node (lf 87971467575436) (lf 105564391079976) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705079) (lf 1008911876090396736) (lf 8120705079) (lf 8120705079)) (node (lf 1603338648727339076) (lf 8560027917512914272268) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 1138788) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 94566053871660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 1008918473428697164) (lf 55531042086981) (lf 55531042086981)) (lf 16175177905)) (node (node (lf 1433739) (lf 8264952078723155656732) (lf 1433739) (lf 1433739)) (node (lf 8633913991695749628042) (lf 8855446060660679245876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 1103475376321282056) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 14429642899) (lf 8634085118581622439964) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 105565599039546) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 794701) (lf 1103496269055787046) (lf 794701) (lf 794701)) (lf 3342663)) (node (node (lf 14966595743) (lf 11275272232) (lf 14966595743) (lf 14966595743)) (node (lf 105015911211163) (lf 8634085138372831739968) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 6051252716781923729434) (lf 127008828350631) (lf 127008828350631)) (lf 85770967482396))) (node (node (node (lf 1122439) (lf 128652189450324) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 837768492375031860) (lf 22542605918217) (lf 22542605918217)) (node (lf 963883583311200390) (lf 1053965465221333076) (lf 963883583311200390) (lf 963883583311200390)) (lf 2007251)) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1103475376589717516) (lf 5839167571) (lf 5839167571)) (lf 3162395)) (node (node (lf 14563942537) (lf 94569274638376) (lf 14563942537) (lf 14563942537)) (node (lf 12550824099) (lf 1008908577555513402) (lf 12550824099) (lf 12550824099)) (node (lf 14967038159) (lf 1103500668712976446) (lf 14967038159) (lf 14967038159)) (lf 3457381)) (node (node (lf 12953329823) (lf 9371954888128416448552) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405487) (lf 123158993305676) (lf 106115691405487) (lf 106115691405487)) (node (lf 15638249640) (lf 8560081973902582349860) (lf 15638249640) (lf 15638249640)) (lf 92368037412904))) (node (node (node (lf 614411) (lf 139647037456484) (lf 614411) (lf 614411)) (node (lf 92919941079177) (lf 12080414772) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246211) (lf 1144046255204073556) (lf 15772246211) (lf 15772246211)) (lf 8523800663)) (node (node (lf 1543675923) (lf 112160655638556) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 128655075131446) (lf 1450159) (lf 1450159)) (node (lf 48934106488855) (lf 1103469879702585366) (lf 48934106488855) (lf 48934106488855)) (lf 3391789)) (node (node (lf 12550627475) (lf 7084369471799921393704) (lf 12550627475) (lf 12550627475)) (node (lf 3691307031) (lf 12885590080) (lf 3691307031) (lf 3691307031)) (node (lf 123709958062288) (lf 6493992579054663139336) (lf 123709958062288) (lf 123709958062288)) (lf 3359091)) (node (node (lf 2886000675) (lf 819749695819005996) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588751548590) (lf 126458199326806) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16175177901) (lf 98965375451188))))) (node (node (node (node (node (lf 548869) (lf 864791193073483830) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 15033204832) (lf 1581121) (lf 1581121)) (lf 16175161551)) (node (node (lf 1155085) (lf 6715371533333206204444) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 139650057355316) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 1035945568885309526) (lf 44535388872717) (lf 44535388872717)) (lf 17114783959)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (node (lf 1433767) (lf 8265060179407863906358) (lf 1433767) (lf 1433767)) (node (lf 122610110881943) (lf 1103496267982045206) (lf 122610110881943) (lf 122610110881943)) (lf 3211569)) (node (node (lf 15944730714125) (lf 8264961092519480180776) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322647) (lf 131954281152576) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 7969786148149640167432) (lf 1859683) (lf 1859683)) (lf 3252619))) (node (node (node (lf 1597587) (lf 963875882702389312) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 9371864818334892130348) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 16107110512) (lf 13356277955) (lf 13356277955)) (lf 1080992568866095278)) (node (node (lf 253969) (lf 774704903452196892) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 1144013269855010868) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 128650914381924) (lf 5302214727) (lf 5302214727)) (lf 210015244501054)) (node (node (lf 10537312389) (lf 1035913683047972892) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766697) (lf 8486511180285328752694) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101272279) (lf 1103486373316771876) (lf 15101272279) (lf 15101272279)) (lf 3522875)) (node (node (lf 2214846487) (lf 864783494143279144) (lf 2214846487) (lf 2214846487)) (node (lf 8120705065) (lf 105561170018368) (lf 8120705065) (lf 8120705065)) (node (lf 1892455) (lf 8560172032700990390284) (lf 1892455) (lf 1892455)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 112159514853452) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (node (lf 13222035588) (lf 9371981929517390020684) (lf 13222035588) (lf 13222035588)) (lf 132507057856689)) (node (node (lf 1433759) (lf 7084369465202851627036) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 1144013269855141940) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 1103492968507588616) (lf 132505178595533) (lf 132505178595533)) (lf 3244301)) (node (node (lf 118209782210711) (lf 1053928081826021404) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 112162668904506) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1103492970789290026) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 14966579351) (lf 963862685006069800) (lf 14966579351) (lf 14966579351)) (node (lf 102816283967642) (lf 1080969471202197568) (lf 102816283967642) (lf 102816283967642)) (node (lf 62129454243941) (lf 8560036935707285307424) (lf 62129454243941) (lf 62129454243941)) (lf 85770967646236))) (node (node (node (lf 9740061023700435124228) (lf 1008923973335646294) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 7896071253637961613364) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 128649974808660) (lf 1663051) (lf 1663051)) (lf 1859795)) (node (node (lf 10805715085) (lf 837755300651417628) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 864791190724673590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 1103496267310956556) (lf 1728659) (lf 1728659)) (lf 3178789)) (node (node (lf 118757994446984) (lf 7084360464600666636328) (lf 118757994446984) (lf 118757994446984)) (node (lf 1387137825643986964) (lf 1144016568389894202) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140202699579599) (lf 1103500669249847366) (lf 140202699579599) (lf 140202699579599)) (lf 3359083)) (node (node (lf 15100813469) (lf 1053934679835361320) (lf 15100813469) (lf 15100813469)) (node (lf 140200686117047) (lf 139651667968076) (lf 140200686117047) (lf 140200686117047)) (node (lf 199018786078762) (lf 7969849215037097885734) (lf 199018786078762) (lf 199018786078762)) (lf 1080958477897957420)))) (node (node (node (node (lf 1106053) (lf 963870384875814966) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 864785692092792876) (lf 15235113123) (lf 15235113123)) (node (lf 4362477601) (lf 15033368672) (lf 4362477601) (lf 4362477601)) (lf 16175128751)) (node (node (lf 81000834017453136398098442) (lf 756690504942682140) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792726454291169416) (lf 918833286741590068) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871693) (lf 1080981566367072342) (lf 130305886871693) (lf 130305886871693)) (lf 16577650871)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 1008906378532257846) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653068439) (lf 1103509462390210586) (lf 135804653068439) (lf 135804653068439)) (lf 3391797)) (node (node (lf 1946329101) (lf 819747499211669544) (lf 1946329101) (lf 1946329101)) (node (lf 1107986125593821334) (lf 8265060184905422045248) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772475619) (lf 6051198665889813790732) (lf 15772475619) (lf 15772475619)) (lf 3449251))) (node (node (node (lf 872488965) (lf 105562176946240) (lf 872488965) (lf 872488965)) (node (lf 810742502202319010) (lf 1080958476085788716) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13624729795) (lf 112156897607756) (lf 13624729795) (lf 13624729795)) (lf 1974385)) (node (node (lf 81605370723245044590002182) (lf 9371720694350722990108) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361715875) (lf 8634040095779488186420) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712335) (lf 1103458883646619656) (lf 1712335) (lf 1712335)) (lf 3195139)) (node (node (lf 810733704834072708) (lf 1144000075715477532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132504104607917) (lf 9371954895824997842998) (lf 132504104607917) (lf 132504104607917)) (node (lf 14161633435) (lf 1103496268921569316) (lf 14161633435) (lf 14161633435)) (lf 3522881)) (node (node (lf 4228112411) (lf 112161460944936) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 8486466149786613104704) (lf 34638576050203) (lf 34638576050203)) (node (lf 15638257891) (lf 6051252713483388846100) (lf 15638257891) (lf 15638257891)) (lf 10470088732))) (node (node (node (lf 11074183301) (lf 123154362794068) (lf 11074183301) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 8264961099116549947444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664488512300269574) (lf 1035945568885194836) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 974947)) (node (node (lf 1187857) (lf 7896026204447548293148) (lf 1187857) (lf 1187857)) (node (lf 1351106279510409228) (lf 9371999930721760002100) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 132505178579089) (lf 1103509461182251016) (lf 132505178579089) (lf 132505178579089)) (lf 3178773)) (node (node (lf 14563860629) (lf 1035913684256079900) (lf 14563860629) (lf 14563860629)) (node (lf 12282405043) (lf 12483067962) (lf 12282405043) (lf 12282405043)) (node (lf 17114603743) (lf 1103489672657010736) (lf 17114603743) (lf 17114603743)) (lf 3424599)) (node (node (lf 10625612834976808796176) (lf 1080956277062533160) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 8855491103254022799424) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500754985) (lf 8560199065293870940192) (lf 66527500754985) (lf 66527500754985)) (lf 810740301231980584))) (node (node (node (lf 1188972292932182022) (lf 1144031962425442390) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 2751766537) (lf 8855301945472603127860) (lf 2751766537) (lf 2751766537)) (node (lf 13893214411) (lf 1053968763756265556) (lf 13893214411) (lf 13893214411)) (lf 2007221)) (node (node (lf 11879456905) (lf 7896071240443822080028) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 9371810780636921724982) (lf 4228259887) (lf 4228259887)) (node (lf 5973385237) (lf 1103469879568367636) (lf 5973385237) (lf 5973385237)) (lf 3227943)) (node (node (lf 10404098780955983101962) (lf 7896017203845363302440) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1098977826827436180) (lf 1008908577824047162) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690018385) (lf 1103500669920936016) (lf 53332690018385) (lf 53332690018385)) (lf 3539307)) (node (node (lf 12953329809) (lf 6715425585324827770924) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 15435874388) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442795) (lf 8560262121186212380714) (lf 15772442795) (lf 15772442795)) (lf 864790093830291508)))) (node (node (node (node (lf 1597573) (lf 12483387450) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 9371810775139363586092) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953567408) (lf 983140) (lf 12953567408) (lf 12953567408)) (lf 15772475599)) (node (node (lf 112711552868493) (lf 8633832917002489233436) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915941000) (lf 9371864822732938641460) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 936861435992506508) (lf 8855473106447699329120) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121032793)) (node (node (lf 46732801122323) (lf 8486421093999130017820) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 1080963973643927606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076770979996205891734) (lf 1103492970118201376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178809)) (node (node (lf 88521223348365) (lf 7896044225443127574568) (lf 88521223348365) (lf 88521223348365)) (node (lf 3691421737) (lf 8855355995265201438784) (lf 3691421737) (lf 3691421737)) (node (lf 15772442787) (lf 6051252709085342334988) (lf 15772442787) (lf 15772442787)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 14362402902) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202318980) (lf 963864886311043116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15235375299) (lf 112158239785036) (lf 15235375299) (lf 15235375299)) (lf 1657386792259289136)) (node (node (lf 1433745) (lf 7527082315773431414812) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 1008905279289163828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 1103469878763061256) (lf 14966972615) (lf 14966972615)) (lf 3178761)) (node (node (lf 10256777044238822162438) (lf 963856090218020892) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132503030800529) (lf 1035927977907241014) (lf 132503030800529) (lf 132503030800529)) (node (lf 14094516378) (lf 1103475378334548006) (lf 14094516378) (lf 14094516378)) (lf 3211591)) (node (node (lf 10805829787) (lf 11275108392) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 9371909865326282195008) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15638257831) (lf 7969741119849947774998) (lf 15638257831) (lf 15638257831)) (lf 963856091224653852))) (node (node (node (lf 188423) (lf 126452897726548) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 819754096281436212) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1144031961552699476) (lf 118211393151171) (lf 118211393151171)) (lf 1666396739890462770)) (node (node (lf 5435957261) (lf 819740902141902876) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 102266795671606) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670224) (lf 1103469879031496716) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3277079)) (node (node (lf 10805747849) (lf 1080949680529866780) (lf 10805747849) (lf 10805747849)) (node (lf 12550856883) (lf 12483231802) (lf 12550856883) (lf 12550856883)) (node (lf 123710025162911) (lf 1103500667773452336) (lf 123710025162911) (lf 123710025162911)) (lf 3375461)) (node (node (lf 10805829789) (lf 963862687287787560) (lf 10805829789) (lf 10805829789)) (node (lf 69823216705583) (lf 1144019866925072448) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642281) (lf 7969759141945038684196) (lf 66528037642281) (lf 66528037642281)) (lf 918826692289069096))) (node (node (node (lf 106507) (lf 131950455947364) (lf 106507) (lf 106507)) (node (lf 7046832169) (lf 12080283700) (lf 7046832169) (lf 7046832169)) (node (lf 15772262603) (lf 128650914381908) (lf 15772262603) (lf 15772262603)) (lf 8121147479)) (node (node (lf 14027202705) (lf 8633941003393546321948) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 123157516910646) (lf 11879702699) (lf 11879702699)) (node (lf 1761367) (lf 1103489670777962516) (lf 1761367) (lf 1761367)) (lf 3195179)) (node (node (lf 10537361555) (lf 8855247895680004816936) (lf 10537361555) (lf 10537361555)) (node (lf 3691405335) (lf 1144016568390025274) (lf 3691405335) (lf 3691405335)) (node (lf 123710025179297) (lf 1103509466953613406) (lf 123710025179297) (lf 123710025179297)) (lf 3441009)) (node (node (lf 8265006124671624773776) (lf 9371756731943835041836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551833775) (lf 17046683732) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906726093) (lf 8560262142076933308496) (lf 15906726093) (lf 15906726093)) (lf 963869285364187188)))) (node (node (node (node (lf 1204363) (lf 12886040640) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 15436021862) (lf 1597507) (lf 1597507)) (lf 17114652879)) (node (node (lf 112711552966797) (lf 6862963500321660567580) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 1035926877187506228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1080987063925211232) (lf 1695823) (lf 1695823)) (lf 2089087)) (node (node (lf 10182836931262867980292) (lf 9371864809538799108124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 963870382527004726) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 1103509462792863776) (lf 53332287348821) (lf 53332287348821)) (lf 3309881)) (node (node (lf 86321998758028) (lf 7527136365566029725736) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120623145) (lf 105559827841088) (lf 8120623145) (lf 8120623145)) (node (lf 1603338648727339044) (lf 7969759128750899150860) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 16107266160) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 8855491092258906521644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 11953868503918561476612) (lf 8486511192379956658252) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16175145169)) (node (node (lf 1695883) (lf 810733701544968220) (lf 1695883) (lf 1695883)) (node (lf 1417261) (lf 1008905280631341108) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1103478674856214536) (lf 62128917192781) (lf 62128917192781)) (lf 3293449)) (node (node (lf 12282224791) (lf 8855446047466539712540) (lf 12282224791) (lf 12282224791)) (node (lf 8855234388183685070992) (lf 864793388674187322) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 794653) (lf 1103500667102363686) (lf 794653) (lf 794653)) (lf 3162443)) (node (node (lf 10671579287) (lf 139649252048936) (lf 10671579287) (lf 10671579287)) (node (lf 102816351084699) (lf 8855446067257749012544) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 6272613645666841002010) (lf 16577781927) (lf 16577781927)) (lf 85771235917852))) (node (node (node (lf 1237127) (lf 9060679764) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 8264979113515059462196) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177349128326) (lf 1080987063388209236) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007219)) (node (node (lf 3288604689) (lf 837755298235498524) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 7527136373262611120182) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761491) (lf 1103486371706159116) (lf 1761491) (lf 1761491)) (lf 3195163)) (node (node (lf 87970997764232) (lf 774711500521963560) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550824083) (lf 102261292957754) (lf 12550824083) (lf 12550824083)) (node (lf 17114587351) (lf 1103509464806129726) (lf 17114587351) (lf 17114587351)) (lf 3539301)) (node (node (lf 15100813471) (lf 1080956277062664232) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405471) (lf 13691027532) (lf 106115691405471) (lf 106115691405471)) (node (lf 131957033582760) (lf 8560172045895129923620) (lf 131957033582760) (lf 131957033582760)) (lf 92368305848360))) (node (node (node (lf 1155211) (lf 1080992562758418538) (lf 1155211) (lf 1155211)) (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 139646433427540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523800631)) (node (node (lf 1812111379) (lf 10469670940) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (lf 3440941)) (node (node (lf 6862900449933387776138) (lf 100066832859176) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 117660629778496) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958062240) (lf 8560027915313891016712) (lf 123709958062240) (lf 123709958062240)) (lf 3391859)) (node (node (lf 11208532131) (lf 8264961094718503436332) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751548574) (lf 128657222615126) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15906480301) (lf 1053941277911760948))))) (node (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 837764094328520748) (lf 12013854883) (lf 12013854883)) (node (lf 4362592305) (lf 126458870415456) (lf 4362592305) (lf 4362592305)) (lf 16175161519)) (node (node (lf 80999653353768227677749252) (lf 7084306414808068325404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104984289445) (lf 918833285667848244) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167947789) (lf 1144031961552814166) (lf 5167947789) (lf 5167947789)) (lf 17114783927)) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (node (lf 1564847) (lf 918834386253217846) (lf 1564847) (lf 1564847)) (node (lf 119311441649815) (lf 1103509462121775126) (lf 119311441649815) (lf 119311441649815)) (lf 3244337)) (node (node (lf 1946378261) (lf 819747497869492264) (lf 1946378261) (lf 1946378261)) (node (lf 855784546461073558) (lf 12885884992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6913040483) (lf 8560081958509419560968) (lf 6913040483) (lf 6913040483)) (lf 3375481))) (node (node (node (lf 1597603) (lf 1008911878976176192) (lf 1597603) (lf 1597603)) (node (lf 95119098552453) (lf 1008900880974118956) (lf 95119098552453) (lf 95119098552453)) (node (lf 13624713411) (lf 139654083887216) (lf 13624713411) (lf 13624713411)) (lf 1144046262452601006)) (node (node (lf 385041) (lf 774704904525938716) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 8265105214304626065460) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 1144040757646000230) (lf 14027448523) (lf 14027448523)) (lf 17114587327)) (node (node (lf 12147990677) (lf 1053928081825890332) (lf 12147990677) (lf 12147990677)) (node (lf 97318390276241) (lf 8634085132875273601078) (lf 97318390276241) (lf 97318390276241)) (node (lf 15034163414) (lf 1103489671851704356) (lf 15034163414) (lf 15034163414)) (lf 3244351)) (node (node (lf 4228128799) (lf 8633941009990616088616) (lf 4228128799) (lf 4228128799)) (node (lf 1405158271735988264) (lf 1144019866924777536) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 57731273252903) (lf 8560262104693537964044) (lf 57731273252903) (lf 57731273252903)) (lf 819740903148535836))) (node (node (node (lf 10000375941) (lf 1144026464598868044) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 7527091336166825705524) (lf 127005875314855) (lf 127005875314855)) (node (lf 112163408068740) (lf 1080976068808933452) (lf 112163408068740) (lf 112163408068740)) (lf 132507057660081)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 8855473082258443518004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353743) (lf 1103496267042521096) (lf 132506252353743) (lf 132506252353743)) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 1080949679992897564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 12482936890) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701911) (lf 1103496269324222506) (lf 69825498701911) (lf 69825498701911)) (lf 3342673)) (node (node (lf 14966841503) (lf 1008898681950863400) (lf 14966841503) (lf 14966841503)) (node (lf 855786745484361882) (lf 105561170149440) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500755045) (lf 8560054950105794822176) (lf 66527500755045) (lf 66527500755045)) (lf 85771236081692))) (node (node (node (lf 1188959098322862084) (lf 1035945571368353878) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 57727112241161) (lf 8265006135112823734324) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175202411205714526218) (lf 131948912345172) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1859763)) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 8633941017687197483062) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973385299) (lf 1103500665357533196) (lf 5973385299) (lf 5973385299)) (lf 3195173)) (node (node (lf 118757994430600) (lf 98967321215016) (lf 118757994430600) (lf 118757994430600)) (node (lf 99517816152213) (lf 963872581550260282) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699579551) (lf 1103509465343000646) (lf 140202699579551) (lf 140202699579551)) (lf 3391851)) (node (node (lf 106113677893777) (lf 1080956277599633448) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200686117039) (lf 14362001492) (lf 140200686117039) (lf 140200686117039)) (node (lf 1630361895557480490) (lf 8560262118987189125158) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567329103916)))) (node (node (node (node (lf 1138821) (lf 963870385144250422) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8265006130714777223212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441187619047604256) (lf 139653010145376) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17114734799)) (node (node (lf 112709673787525) (lf 7895963154052764991516) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044931881915957412) (lf 8486421107193269551156) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306155323533) (lf 1053965465221365856) (lf 130306155323533) (lf 130306155323533)) (lf 1144050110474928310)) (node (node (lf 14161240211) (lf 918820091528314908) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 100062269702198) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002144061571270) (lf 1103472079396962336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424565)) (node (node (lf 88521223397525) (lf 9371765736944066543656) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107989974220062870) (lf 918839883811356736) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (lf 3473785))) (node (node (node (lf 1409359877) (lf 105562445381696) (lf 1409359877) (lf 1409359877)) (node (lf 774711505958748292) (lf 94566053740588) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 1035940071327039564) (lf 14161600707) (lf 14161600707)) (lf 62129454063665)) (node (node (lf 1187979) (lf 6715425576528734748700) (lf 1187979) (lf 1187979)) (node (lf 129205167055019) (lf 8855401024664405458996) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1103463281693196296) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 1237015) (lf 8265105201110486532124) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 1035927976699265078) (lf 132503030833297) (lf 132503030833297)) (node (lf 14899888330) (lf 1103500666968145956) (lf 14899888330) (lf 14899888330)) (lf 3547567)) (node (node (lf 6375596059) (lf 11274977320) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629418) (lf 8634040102376557953088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 128108608643271) (lf 6272613642368306118676) (lf 128108608643271) (lf 128108608643271)) (lf 918820095219302428))) (node (node (node (lf 13221666949) (lf 123154631229524) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 819754094939258932) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736546106338197510) (lf 1053959967663112276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974899)) (node (node (lf 1140957193) (lf 8264961085922410414108) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 1080962874669400116) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 1103463281961631756) (lf 132506252353681) (lf 132506252353681)) (lf 3162391)) (node (node (lf 10805764233) (lf 9371981903129110954012) (lf 10805764233) (lf 10805764233)) (node (lf 12550840499) (lf 126456320278586) (lf 12550840499) (lf 12550840499)) (node (lf 15101321375) (lf 1103490772168654896) (lf 15101321375) (lf 15101321375)) (lf 3490135)) (node (node (lf 10625756950164884652048) (lf 92367030485032) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956087) (lf 1053947873974894656) (lf 69823350956087) (lf 69823350956087)) (node (lf 66528037642341) (lf 8560262115688654241824) (lf 66528037642341) (lf 66528037642341)) (lf 819747500218302504))) (node (node (node (lf 11342520453) (lf 123154362826848) (lf 11342520453) (lf 11342520453)) (node (lf 7046766629) (lf 864790092555223092) (lf 7046766629) (lf 7046766629)) (node (lf 129206509478091) (lf 1080990361923141716) (lf 129206509478091) (lf 129206509478091)) (lf 2023543)) (node (node (lf 14026940553) (lf 8265006121918684200988) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1103472078591655956) (lf 48933972254741) (lf 48933972254741)) (lf 3260711)) (node (node (lf 102815008792731) (lf 8264952085320225423400) (lf 102815008792731) (lf 102815008792731)) (node (lf 134152566636692) (lf 1008908579166224442) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332689952801) (lf 1103509466014089296) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 15100813457) (lf 98967589650476) (lf 15100813457) (lf 15100813457)) (node (lf 140200551866551) (lf 15704342612) (lf 140200551866551) (lf 140200551866551)) (node (lf 15772246187) (lf 8560262124484747264048) (lf 15772246187) (lf 15772246187)) (lf 12080701492)))) (node (node (node (node (lf 1204359) (lf 102263910203450) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 11543412780) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953567392) (lf 17046683748) (lf 12953567392) (lf 12953567392)) (lf 15772475567)) (node (node (lf 95118293049477) (lf 756690507358601244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 963869282075836468) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 1035951067651424352) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1693419988264484952)) (node (node (lf 46731190509573) (lf 8633995046589074866204) (lf 46731190509573) (lf 46731190509573)) (node (lf 91882494649641645491159056) (lf 100063611879478) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798002144061472918) (lf 1103496268653133856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211577)) (node (node (lf 720662262378037388) (lf 8264979106917989695528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120623157) (lf 918839885153534016) (lf 8120623157) (lf 8120623157)) (node (lf 1053968771877191842) (lf 6272613637970259607564) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3416479))) (node (node (node (lf 2483134469) (lf 15033491552) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1008900882584829996) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1144026463994544204) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177961)) (node (node (lf 1695889) (lf 810733700471226396) (lf 1695889) (lf 1695889)) (node (lf 8633913991695816810634) (lf 8486511179185817124916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695943) (lf 1103472077786349576) (lf 1695943) (lf 1695943)) (lf 3211529)) (node (node (lf 10671546515) (lf 9371909845535072895004) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607889) (lf 1053942376416755766) (lf 132504104607889) (lf 132504104607889)) (node (lf 122059885199514) (lf 1103478676869480486) (lf 122059885199514) (lf 122059885199514)) (lf 3260743)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276715) (lf 1008911876358930496) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608413863) (lf 7969849206241004863510) (lf 128108608413863) (lf 128108608413863)) (lf 1008892087498440732))) (node (node (node (lf 319495) (lf 126453166162004) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 9371765743541136310324) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023044291) (lf 123152013983828) (lf 127008023044291) (lf 127008023044291)) (lf 2023669)) (node (node (lf 2214731785) (lf 9371765730346996776988) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 837769591886659638) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653840) (lf 1103472078054785036) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3293463)) (node (node (lf 14563942549) (lf 1144000075715772444) (lf 14563942549) (lf 14563942549)) (node (lf 12282388643) (lf 139650460008506) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862863) (lf 1103509463866605616) (lf 140202833862863) (lf 140202833862863)) (lf 3391845)) (node (node (lf 106113677910173) (lf 9371909852132142661672) (lf 106113677910173) (lf 106113677910173)) (node (lf 96111964126363120197550110) (lf 13690896460) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 132506789404841) (lf 8560054952304818077732) (lf 132506789404841) (lf 132506789404841)) (lf 92368305553448))) (node (node (node (lf 221195) (lf 9060679780) (lf 221195) (lf 221195)) (node (lf 7046766601) (lf 117659824472116) (lf 7046766601) (lf 7046766601)) (node (lf 13893198019) (lf 1144042956669141076) (lf 13893198019) (lf 13893198019)) (lf 8121147447)) (node (node (lf 7674638256168252833928) (lf 864776898415689756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 12214632502) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721043) (lf 1103492969312894996) (lf 52232775721043) (lf 52232775721043)) (lf 3244331)) (node (node (lf 12550643867) (lf 810740299956912168) (lf 12550643867) (lf 12550643867)) (node (lf 4228309031) (lf 1080966173204283450) (lf 4228309031) (lf 4228309031)) (node (lf 123710025113761) (lf 7969669054559328321544) (lf 123710025113761) (lf 123710025113761)) (lf 3457393)) (node (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833759) (lf 123159664394326) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906726061) (lf 8560289168072744091736) (lf 15906726061) (lf 15906726061)) (lf 963869285632622644)))) (node (node (node (node (lf 1335435) (lf 105562176651328) (lf 1335435) (lf 1335435)) (node (lf 95119098552483) (lf 11543707692) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 131957099724906) (lf 4765294659) (lf 4765294659)) (lf 17114652847)) (node (node (lf 6346382602072256233604) (lf 7084324429206577840156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218878664867) (lf 1053941275965423668) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 9372026976508780085344) (lf 5436465227) (lf 5436465227)) (lf 210015244697694)) (node (node (lf 10537312403) (lf 963856087936303132) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 8486466144289054965814) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882133) (lf 1103473179177041956) (lf 66526426882133) (lf 66526426882133)) (lf 3359035)) (node (node (lf 87971467526284) (lf 864783493069537320) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362510377) (lf 1035933474257272896) (lf 4362510377) (lf 4362510377)) (node (lf 13134550210374361710628) (lf 8560054939110678544396) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 1106040) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 1080958476622889004) (lf 100616656707747) (lf 100616656707747)) (node (lf 13691822274) (lf 1008918474770874444) (lf 13691822274) (lf 13691822274)) (lf 16175145137)) (node (node (lf 1302663) (lf 8855247889082935050268) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 9371954894725486215220) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 1103486371437723656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326217)) (node (node (lf 14429708439) (lf 1008892086491807772) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320592) (lf 8265006138411358617658) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 696397) (lf 1103509463195516966) (lf 696397) (lf 696397)) (lf 3195211)) (node (node (lf 12819095707) (lf 918826688598081576) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454634) (lf 1008911877701107776) (lf 104466155454634) (lf 104466155454634)) (node (lf 15503777959) (lf 8560172040397571784730) (lf 15503777959) (lf 15503777959)) (lf 1053928083772227612))) (node (node (node (lf 1368199) (lf 9329115220) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 105565196386356) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 123153356161108) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023651)) (node (node (lf 5436088337) (lf 8264979100320919928860) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 864791189650931766) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 1103489670241091596) (lf 14430134467) (lf 14430134467)) (lf 3211553)) (node (node (lf 972865490509791368) (lf 8264916056523206393896) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1482805) (lf 1053944574500307002) (lf 1482805) (lf 1482805)) (node (lf 14967038111) (lf 1103496271069052996) (lf 14967038111) (lf 14967038111)) (lf 3359079)) (node (node (lf 123708011454623) (lf 92367030616104) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117051) (lf 126457528238156) (lf 140200686117051) (lf 140200686117051)) (node (lf 16108036264) (lf 8560262117887677497380) (lf 16108036264) (lf 16108036264)) (lf 810742500255236140))) (node (node (node (lf 1269899) (lf 139647037456504) (lf 1269899) (lf 1269899)) (node (lf 97318121824393) (lf 128654940913716) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 1008923970986836054) (lf 1679437) (lf 1679437)) (lf 7986798679)) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 12214796342) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 1103473178237517846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457325)) (node (node (lf 1286173) (lf 7527091329569755938856) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 123158187999296) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709957996704) (lf 6494001586253917896712) (lf 123709957996704) (lf 123709957996704)) (lf 3424627)) (node (node (lf 11476967587) (lf 8633895976193365557292) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588751483038) (lf 131955757547606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1080994218401956012) (lf 98965107179572))))))
set_option maxRecDepth 524288 in
private def p27555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc0b6445180b21142227c059089d021e03a8086889b0164226445380b2114a11dc057047508f602b823c82670154099413580aa04d2233c07b08cd11a603d8468811301d4044408d80ea02323b0c78d0efd1d663c687608e9b1e343a6473d8f1a1d6237dc7970df51c663c28718815b1e4c056472f8f261cf2396c72f0e591c9639787248e271cbc38947018e5e1c023b1c7790ed51d7e3bc87628eb71de43ad46ad8f361ab23a8c79b0ec91d1e3cd875e8e531ca43a3471d8ea21c7238dc76f0e351b8e3b786e280171e5400547318f2a1cc2373c7950dcd19563c186548ef71e0432a46ad8ef61952005c6ad00153b2e06b80531d953b9602b8ee49d0f03fc02a8e869d73017c75c4e478102391a71fc0811c7d39060408e409c2b018470a4e1981de3862713c0f31c4d028e03e80a286db19b41b6424b80be092a23ec08308f9094e02f8252849f017c127424d80be0932128c05f04a10aee04082ba8567020415942b581020ad215bc081056d383e0408e0e8573020415c445d80c211720a3c05d028d028603e80a0813f01f404f436b8cda0daa1b7c66d06dd05f603f817c88bf018422f446180c2118222dc06108b538c63368e309c5b10b47164dfd80be37f2765cecb00c93bde2c980289da317d434d46ff8ef21bfa747c48f0d350f5e1bb83d68deb3a3c37a4ec5835a015c1be8ec488c701842314e7384c23b42393c5690ddb137429a43d785e6015c0d683d71ce61bb43c287268db71e4c36d413181f604c277ac02500221112745c0fb1d1501ce02d80729c43010c7104ef3836e032a778c1fd045d38460408e109ddf0c043154eed81ea12a40654eeb81ea3ba625580ca9dcf054c2874ed38196039c078819e8e671ccc35a46ab80a601ec3558ed280db014c0364ee585de39ca39fc7950e7d3b8e04082f501953b8619780ca9dbf014c033800508993b7629285829db7017c17b80ca9db307c420c4ed78ad61302003c37d000d3b56016808a8def1ae437b4ed3893e014c211844e8e871d0c25f46c7899a032a056c6c701591df63cb877d0ca93b4606c80069d9f014c12d803100c90f5e1d683d69d03102c18b46f18ade1302003c05300021d443788239000e000c740400180a61af436b80008e771ca439d46c9875a02b4364816a9d9b039c19c4ecb9d3e0732764c053019e021c0338ec78d721b12762c0ff02611e2e02f878a9d870be41ff429b80f20a6a760c79d0e431e5c3904ebf80b6010407680729d7b039c16b83389d1b01f407382d71d193aee0f885829d730bdc1254e6d8a32054428747a38292105a3c5c2f71cd91d4e3c6878a8e9f1d3c3a987a28e931e5c3a44eb786920ec275ac24707113ace0f584189d6319ec2a386a29d5f06fc2014ead9cde106a755c1e3033d3aa61a583d3076139be0728e6e8f331e6c3cc8e609d4f25742a088809d4b053c1494ea3895a032a357c0e30d5d3a863c286ec9d3f1b8435cc7850d713a76213849a9d37031c2014e99871a100a361c7950d853a5e70187549d27167473dc6551cf61d52746c049013d1ba603c805703f63a4c14e86eb0f2a1bd2365c1eb08351ac60a7841a8d5f01f401f809e8d571cec05686b10d9501a637486f10d561abc35a87391d1a01a274ac6f10ea21ce2749c1fb0475000603280010261387e0218e1e9d231b0c747c7950e091b4e3c286d28e131abc3844e8d800a113a737c07d032a39ba745c05506c60e9c09887150d9f1e4c3674e71815a39c435a4e8983c6106a73ece7d0dd13a1e0d581309d0b1e4c37446dd8f2a1b72399c7930e651b2636e87950d913a0e20883fe8dab1b543b786ee9d0304c40328e7f8d9e39f63c986b49cf71e6c3bd4e7980aa04c2372c6e503f20d8c01d821a9cef1abc3784e7583d615fa3b3c79d046b1e5c3b3422d845a004c11a4e7383f608e2738c7930d8d39be023809e9cdb07f412544d789ae1a823bbc7a10c661ace35987769cd715142bf4e6982b6106a70bc6710d423816702869687fb011470b43fb87fa03141fd4e5583e2106a38fc68d02820d5c1c542099caa1c7a103c207041219aa733c07102c939960a0838c9cc7024c24d4e618ce21a8a72fc1e1033d1c363cb870c9cbb049c72dc66d069a0daa100c20100513966024822e9caf19f43514e558f361c2a3bfc77f0ca9394e07883388e971e6c3a54e5187820f0c1ad82b48e1f1e343874e4f866e0c8c0654e4d8c6e1a6a725c023004a165a724c09303d2066a723c20d06020ad2722c1e70126066a721c6590d35390617f82b29c7f0bf415a4e3d8bea11d424944d78c621e643cd877089a3134405b84d69c77004401284409c730f041e28e37810207fc17f82b49c6b0f7c1e043698cda0da2719c76f0da938c61a78368902f02041e288169c5f02f4061802884030804101866a8a231a242888061095e1172716c061095e116a715c64b05f638a625c80ca9c4f15dc712c4ab09a9388e06281f49c43016c076828500e5387e02d828900e5387609082230051386e17d86288a2f145c33085109c3312a426a4e1780b603bc0394e158952116a709c65b0d35384618082b69c1f08141594e0d8f121d5e3cb87569c17196c704c5fd0d35381e3348661048e0e32702c7871c071e6c3cc4e01861e18d26ffc34b07960eba6fec20505fa094a6fdcb7d0a422dfa6fcc30f058d) (q (ReplayFast.packedGroup 6 0x178a81bc5fd013a0b8a786c08301023c3281ac415061218ca819c73d0ee940c60aa841aa05f07c420b502d810601f4010800f088a1252815c219058d40a6439853910bd409e40081190f8d409610a85a2a0471514299501f810601fc2994efb83463bea42dc3331ca91f0680f90030f82216c2a0884f1b26408c2a18daf1089408e2f080bd0176189a42dd01f20061f04811885b2036150c4225023a03e400c2a087c0a043380c350501b810601f4010800f20351f06041807d0042003c3dc87b30a7e1ebc81087c1203717d480d50218a7e1ebc6d780bd017617846c98626a03f14f480185390f65400e03e807f200540762f885f30c5136be2fc8daea037111424c47118eb61c42809c07d01020cb48094d8d80fa01fc80d41839b5a060c6c64daf810601f426484969b2f16242ce4d93810601fc2a685329b1f02046c98d8f030606146d74d8f9b2601f40408d8f0302365a80dc1eb0335406601680648b5b16b433550178d6618c280ac07d001e020400f869b05c60b941928f3ea02717ec1714dbd85320ecc2f28dab8ec61c8a6c9c07d010201fc6c98dbd031236aa808c08300fe13742ae8536a01f02e400e9007028d4036710841aa017154c2be500989aa125a803c08300fe1bb2802c02d00ce3b1c374500383c6066a800c1e3082d3ffe03e807f1ffb07940cd4ffb80fa3fe603f819a9fef1d843cf4ff585fa08141264ff384e216644da4ff184f23bc27f7c2f703fa09e41264fed841608343354feb83fa09f41264fe984b607dc10d4fe782520dba7f2c0e705a2028a7f1c1bf077605f27f0c6790d413f7e0788fdd8372032a7edc0f11fb306ec0654de385ea0b3c0ff82b29b0f3f646c382631bc53f6613a825f04e6360a7ebc5cf18353f562e585c718251e663cc87869fa713747b84fd18b1216827e7cfcb019601fc1e247338c661acc3c7445389421ccc22940879d8e021a7e6c0db1d9d3f2e04082ff01953f262c7868b0cd53f1e05b80b50d4e189a7e2c32b0bfa1bd604a82e285370ba418986f505353f0e06480b7049a004c03941bd837a041c0a34fc1896a11827cec4af1f393efe0df83bb05fe0fe2720c3bb1c813ef617b827f06790d0e07380a286770d0c05a833a9f770f641aa83be9f7302740cf49719f7225c44bb85d1158525c62ea85cf12e13ee656789750ba62b027dbc2f908053ece7d9841a9f6b12e470d4fb39e22160a7d8c04100e536d61bc8db49f5f161c2ce4fad8b561d1c3aa4e938b0e3a4a7d5c12706d53ea62e986969f4f13742984fa5820605f27d1c3c91d613e8617f84009f3f17cc34d4f9d885a11727cdcf11082d3e662cd873d0ed111261088368887f10fc00a8448891703a405144418916109c2204f9788ea3c8a7cac34f07893e4e1a7836c9f230d3c1b54f8f82823e3634685189f170d347bf4f898d1a0e2a7c3c34d06d93e163a886f89f0705dc7c0c4750a693dfe346814107153df6336869a9ef70aa41e24f798cba1a6a7bbc1eb082d3dd623a852e9ee711c42974f7182ee14c27b7c66d1e993db6199841a9ed7089478e4ee1863a3b827b4c1e90afd3d9e0f780ca9ecb14c40b88f638c22183c06581e9099e15fa7b0c611019507a60f481d901953d7623a8f5d0a5d1bfe37f87229ebf3d242bf4f5d8cb63b427adc32d08353d661a783be9eaf0d241d94f5583fe0ad27a9c7530ed13d4619284149e9f16242f34f4d8bee1a6a7a5c4b30c493abe17f83bb1d5d3d2603e80e501953d1e72280cb00fa066a7a2c1cd1e02021a7a1c04b014115de07985769e83113c399c73300c93ba60dd80f31dd11b0636786c09e7f19b41184f3d8066113c39980669e7700fc0504f3985f6190479bc4ad0c493cd62ad8f3389ba14ba798c1bd020e05f2797c5fd09313cb605b80b51c3a16343134f2b86f239e2794c339067e18fc1484f2785f23c1c19e4f25821a0d3c0be4f2389ba15242974ef7828e14140b3418f820606d40c7817c81ab08b4117835106d500e606a8039090a022a087c17d021e14ba762c6570d3539f62ca8ef68d9310c4217866a85e301e417886c88dab169c0358e7d04750df61be8ec50daa08e2790c37d01f63b9436a8e789e3f12dc22e4f1d869a0da208ec0fd02393c6e02e81c301953c662fa85f09de701747794f178c8e1a6a78ac2d90d3515de2bb81f49e270f740654f1185f2071c7754e29838e38a2787c6290c4e3c362c685f09e17107c2264f098c0a032a783c5f90d353c1608081469e0700bc0324f018d861b7a77fc04300e5047601d836302393bf621584449df700b40c18eca9dab12e476a4e29860e38a277cc58d0b813bb62f985f08f2f1e5c7724ed58d4e3872764c02704613a062b881ce8c87190c34d46cd8d9e1b323a1c0ad0e8538761838628902f11fc25f479b8be2165411947978dde1c6c1d347958d4e1e4e18384008f1b0c1c065478581c601ca3c1c425088912462fb82e2885710ac214866a85bb012416e849101451e0616e869a8eff0c1c1fc438f9cee1af40324387870e198c1c746ab894a1aaa034c05900d1144628885128ef304a470e46f189461bc23b7c2ed1d0101d603a8ec88ed701fc40b4131834a04c23b2c0611dd91ba603a8ed482d70bbc374406580a60192035c05300d5019e029806680ef01dc0b5423980ae08e2045c07501150a7603c829c82db) (ReplayFast.packedGroup 6 0x2bda3f5c7eb224220b41cb8804a2ef04fc28b5175837e0ffa8b9cbd3073e279a8b8c3a512d545be1d083a3135545b600a8230a2d70e841cb8adea1e70e848795169864a0b9a8b3c4df0051459633e83cf0d41458e5518a6994c60e6c52447fd8ffa29a28b0d14914cd457e0ea80caa2bb12ec318515b8d12143a8acc2590b55455e3458388a2ab149428751538a46303a8a8c5cb20a9453e2918c0aa29b172c70b514b87422e7a8a4c39b149943b61ef90eca28f173c31951458966189a8a1c7730c61450633c869ea27f03d41a0513d87da0e2a89dc293059e0a4289cc1db082d44de2908be6a26b1384335513382761462898c39d149944be1d08c5ea25b01442224b1387262c4a893c3f3225141262bf869b2092449a4f2c39f074227924d3c39d134d44ae441839d115d44a676286a8a24f19741e05125879a1a82782cf0502c9448e26a907ca2430e841c98810a23f05dc88ece0b0a61446e2e78e04a233411434b86751565445e8468aa6a22b384c29851138742207a888cbc707262cc2573c3a115cd443e1c98b36a2170e3420051098f423ac2527c7630f421a823fec39b149d0dd6152817b06e91fe60588095221600a21dec7610ed10e4626481f10afd0dce296846d08e20a5c041846502f60ef41dd82a50d36195c354837306eb438401484cb012a15fc24d80f122110dce32b805d00be01843fc87fd0ffe1fcc40183910a32162433887e90fea179c26d87690ec20dd41b98d02a21b317c1d08b9aa2171334197849b22130144173510799320e845dd510587422eda881c3971645440664c8397164d43fe1d08c74a1fb3d4c82a50fb921643e62e78908a1ef148c48550f58746269a879c39715c943c61968414a1df081417e82baa1db1aa43418068a1d70e5c58950e98a46147460050e78ea61a5a872c92b072e232a6bacd1d1aea15bc6b750e390ba0e5c40550e1854205e4065508f925635c61d088ea9a373b04350456d9ae215b42b88d1a95cf0e5c57347eb8fd61ffc1cd87e89ae334642b78d70a11b148c5414ef7948a0e6c541444380a2110a36ac1c51ded0bc613386d4835b06b41784fad8b8a3eb276fc6991dbd3c8633c85a88e6f036c39b445381b6114a739c1b11e410df6179837c8d570bac739408b81b61aaa01bc0370115015e02b908e9fd300c47f44fd78b8e3f5a7efc2f91fbd1bc606f86f08edf03743b74075805a01d2210c49f084100d601a908c9f7b03b47de4e478b8a3eba3cac1c70f2915de0dd85768263015409846e9819e1ba23c2c03f0f0917b62f68e469c1f0bf470750dfa19a435c05150dd809208ca86dc5d708b9436623e802708663dc415c50d78026005486ac2b5019211f2869c1770a6543460bb90cf8a6219a41e250cd816a02dc15a802708f9432e25c83010195432633183bea18f0c2420c50c5864a1062861c219059543063318e34a17f0d541c450bd8612106a164c76d0e020b2285dc5c9042a3eba36bc023002208c2127c1fd049d0e3e33385c08007036400140a786f6098c07d802f014e39e405480a5071e08f2053c02f04c61b5c7198e770d7608f40538064a17319a41c6478b84f21e2a782cf0502cd01a625983010bde1892001c00300d108e60fb8259047142de2ae8fa6a16b01340964ca78cfe19d433d8ca6a167039c16b833ea16329ec5f581191205142e346850b0719175660a85d5136926b621d89aca15f17142e78c1ca15b30547ea8c10810f00b404350aba06618ca854c1f705e608e279dc0e31e75429e0ff822ea14b07047d250a38b2200a2702c6711c0a1a7a233c4251c291086210848108cd42861e28402a13f16cc78f4e3f840a38fa043c0cf010e019244cc0d700c9084e84f82131132085c45342138426085445e509f9102224c10c8882a13b0ce42fd8340a13700bc06c8064a13342645cd851f177d426628e85211749425e0e184008c4707f412946218c4203243114fad8b0e3eb47d7509585ee0932849c04b013d2196432884d0a422122432c5230a3e219231bc0c3018218dc3134f45831203447a2509180c2003400c8f3f1a5142360c4908ca11f01e40fd800aa11b0344044508b80c2017c34485c0a113005c006812c81170b140455087853237fa382c6e70e0942162fd869aa10719142ef50818b0e166a003c2f3000d41fe338869ea0fb17f404e849a8013030c00d8008a0f7108c2334f418432168a004c5f90be611f2001c00900063d0283cc47f088d41de29c8830a0eb006c00684449e7b107c79e5073818602fc030805d0ad2137428a507182ee0662837c05f00ba0d341c6506d8a72202a6e8c05f20da09cc1368dd0a0db017c02d8d7f04d235e2835c05f00ba0f941c34edf9e7e0b9239bc6bb0e6e3b7a034c069047541a63328669041d419e717845c9fd716dc7f54207840e092a795c1b101f63caa832c4df086a19aa831c0b1015e109c0278028a0c311b479a505f8cda382282cc1f320b1417626e864f8c9e1934298852f02d211941d88dab0bc5416e0498496a0b3132c2bf505788ca178a82ac6730d2d414e346866aa0a316242cd504f82821a34825504d8d0e0f94354504b89ba14bc7ce8518a09306e47e550478bc61d9c34f50458ce21a5a821c19b0332011c051504188ea126281fc68d0a1d3e662c48f990bc540f62c4903b8eaa1d442f150398b16))) (q (q (ReplayFast.packedGroup 6 0x44a45ce47e3899215fc3f191291419463e264857f0fe644a45314339867243fc8e483a118d23d7e10c8f5e867346744f88a9f15362a8c2c4839b14920ce42e190450f121d5c11a918f2072085454e85d712d5467655283a118f944be1b987bb225e472c29e8c5f17361a6c32b919d072e2c328e7c3d9239b0ccc20a51cb8f76471a897d1c70a7a44ba8e4c3a1145d471e29e8a9898c314f463051bb85f6192a81fc35520771a2c1c6484d89ba40fa3ddc541090e0dcc3dd903b231a213446088ab043225448d8c4c908ca3d7e2c48f5ea0771eec2a0918d113f14e449f484da31a25223dfc53919311eee2a0848708da020c8d887bb109a13242bf918d0f7e0e8489488f4909b463429c893a8f7746c42a0848708da0dcc04191bb238e46343dd85890992119444f903b1099227e2c4889f207708647afd03b231d227e7af889e8f7713242bf88f10f7644a28e3d1bb236215041b9918d238e14e41cb88cea38f14e47af88eea3770e848d8c541231a22ca8d3c539117546767dd83d9211d0ce60e484050c960bec315830901e2178c34583390eda091c396840f079242fa8c7c5891fa2167421c85c30936192c04283090bc63e141665187812607840cd518589ba460e34681410a2544a634d90590cba077c06583db2225449e264857ea23f393c20d49f7874227da889c301077d4436264857a878f19a41e350e1866a0c84065508f9c7e42fa7afcfbb07b21a6c71f8657217d121e1b98487232e466c7af908f21c2232c4758393116d4386243908f21c2466c8cb910d15be0e5c5d2510da32e150c1c98b02a217150c61650e1a11e437e2a18a86a11f0dcc2438541211e465c8cd8f5f21aa14fc1c988c8a1ab14fc474508f9ebe14fc45a4f5fa1a2183c86c4487890e434486a8f5f116e423c7dd90e4a11f121c8688f5f211e43562438f5f0a862a1c8688c35074246fc7dd902a9ebf434429f8541116a43442a0853f1236150429f8f5f1f76467a824c397161d40ae1cb8b029f8b0e845c54c7fa07224524ffc1f10af924861d088f0921f0e5c4ff46f58a3e148c63f448786e6119414b86f5124229d41ba8487124d0dd61ba90d721be38fc04190d902ee066c06480c708ee38bc298819d1ca2082c330814903c6442a243c8a5121e248c10c8f4f0ed21db439e87011fa2121c16549218a862f5a37ac53f0a82248437a918d122d24868c6891a8deb119414b837321be14fc29c85410dea3d3c3b6870112423f148c6919d11460c248154fc5a1be435c1ba853f0a7215044908e3f01063d7c86c81770336032406384771c5e14c40ce8e51041619840a4910a9ebf1504615c53f23491bd648986f51875248645a86f5151521361cb889a8ff312cc06547b786aa0f641e047a98d1642fa37ac1771ff90dd6011802521a90dce4908373232e466c89491270d36196c29883bb02ee1bd41ba91870fe50dd62a087a90f8a0e6c3d34373924211b41b990cf02f23f141ba43bda21a2a621bac08323090dce490846d08e2468404182a1054a447c3fc837506e614f449587b1019643848c783dd07da23ac1cd88ca86e70dd44908083234211c415287f908da1edc1de839106e51ede42e8c5f21c21324824437386ea248404191a108e20a943fc846d077a382c29890e122260dca1dec2a1052e11b4041846518c2213454c8c5b0ce2032c870918f0a620fb426c8b0d068e315c2c483bd1e9d0dd64908083234211c415287f908da447c29c854106ea30ac34d865b0a6243841c887b686eb468415287f9223e24fc3e284c906ea4122615c5410a72248404191a108e20a943fc846d223e46c4705853121c20dcc1d087a8924346348c19129224e1a6c1f8865b0a620eec7af8911922230ac487853b124130ae29e85431855244629f85390a8224428c1d18d2376460c8d351c5809202828ddd18d01060a948d3832d0d3612cc32d847d0a62006c00a83bb21c2106407980e50c960b9c77785d71e7d469e8d391bf2376470e49591c18a8630d28dfcb8b0a8623aa8decc310a86249a8ddd1bb074222da8ddc54307422a1a8d3c53f0a82469c45a516ba2d62a8c8c58ba4a2d745ac534508fa11e22da388c71106c93d7e041860f08fa006c0658ee1099e3d7c17151b987262caa8dbc5c720a946d61d189a2a367129c2bf4a55874229528c1c32d09660b84171847d0092009c05080b501d2192c8c1862aa36323bc1d088ba8b2f19d45da4435886a165a584c393161146be1ce8964a35b29841cd8a46a1eb0e8487a51ab852a3cec17351a9873e270a8d3c8e90742246a8d2c3a111d12e461d08b90933b0e8c4ce51a3874a25a28d0c4e502f614c28cec91b233a467e1cb88c8a33b0f6420a519b87be44a28ccc4a708f9465e1f786870d5146561d08b8e97fb147c5fe519386aa3f228c8c42d095e11f28c7c5310cd20f028c6c17722291bd604184b30de9462e1c98b1694ab0e7c4ec497792ee0e6452a50c9a1921aa28c4c39f112d461e40f83a110b9461634d865d0cae0efc37a805d00be030488546f5860e1bd27e2c46d01061a6c1968fc50cb6197417082e30a620efc244809b02f20f6c32580cb0c5600648c1c5d704611bd677086f5019546060098444a2ff1a14335517d894e15ea8bdc3a3110945e61cb83a3131526261d18988a243173c54049e593ca2f3a402cb810736) (ReplayFast.packedGroup 6 0x14e463443bd94860ef284cce7b1f5d2c268688abc94d32c2454943bda3ce0ef2340c5d324690ef69058a69077a426434083a12216482c53483bd21324524340cc99146e320455e82190d02442c5954681868e1a043855099977e283c5dd8ba914ce086484c8675246a171c2e78bb90c122ef2534c539241648dc8c5910b074229a28c5caa302ee44bc8c55237974a2e645318a0d1742426433a8219246a171c2e78b9f0c122e8a91ac6971c1a365a919c33f01ce03c40cd52318c22393c8d2d1a50195487621d8be090df05dc7288e4510de487433483c1078a0f747e5922f88da12e48695021a0421dc2385c58909b61ab43aa870b1fa213c41b2522d8132067a90fc17708e2487a3b0c3470d021d82915c53918ed48a629c8aa4a42b3a5c6cb520da44e1d9c3524df9861e103c90692151bf1293e52792278b121792912c219059648846cb52238292145290fd21f06b50dd60bb83750a6547560bb8f710a6a458c8ea52218e021d7290fc1250132067290ec1770a6a3dc423691630ad1486e246819aa40705dc90152198ac211b4299521782ee394290ac2111c61484e1828206a423122c774819aa41f02dc2b4520582ee4812395c6b30e5548361e482971eb145fe26f917ea4170d3c7d547bf8f7e31d2904c4df0cd5481e2328439092548161a792039c7238c2900c04b03393e861e28fa1078147fe33c8bfaa3fb0c3c31951fb952614fc55151f78a7214ec5434a8b953214fc54551f5a3ee47d28fcc67d0d3d39461ef8e50a3ef14e429d8c34a3eb317c29f8c3ea3e712c423e51f1872e2c2a8f7c4dd231d47b63c7875f0b5547ae0f18f6ca3d30e4c5c351e787be40028f2c199033a03940514fbb9f7638fc34391a0a35f2f5c29d8be8948715747e9496392c60e6c8d7496392c60e9452151e38cee19cc58851e1962e0e544e751df87460e5c4c051dd872e2612846ca79211a29d24c6c98d07260e544d4497b87420e8c1cb897aa2c702e48b151db87420e8c4cf51d5896215a2804c07d010602bc05e9008a26f016c02e8164a1d34754874913717e537de6fa8dcf0ade37da8ecc35b077d475e00c820f0556032a8eacbe9181a147c5fb51d380fe007c81c51d181e6398a8e5c58b0bc925de4bb8a6e8a5b14b453851c987820f0c040835aa38301fc04083c286b70d6c1ae8028a37b01fc03e819c9ca30f0c0408e50a18343048d651b987be105a4c6c98d073e2baa8d8c49901d21352728c3df1ca20c041e151ad87be1aa2409c397102546960f384189d6b1a2c75a51a187b242fa8cfc3d9200146762e58630a33743441cb83a115c5463e2e084b708b5458e06281c71ca1423e1aa908ea25f0d541f783c0a2530d541f783be927724ec29c853d124d442e1aa83ef0d0e423a49dcc5b0a8224ea3a3c5ff0d3513e62c38e470eaa1d6c70187470f1e450479084f922a143b61ec8416922743b44895109808e027a87fc6fb0f112b361d08acca1fb194c1b2508fa11e0efa872c68b0b2219aa86bc4011ca143468dc8bbea19b0e944b65039878a0f0417f82b4a0570e6c5224fc59c1a1a5a7afc667077d23a64748b8d0a8623ba474c53b0a7a23a26b8cd711516150c45d4d718a7614f445a4c7f86660a3a501c32905cd245e81c85c721f92456213912c8fc70e5c4fe47a987b21da612387a88d8f0e5c501452d874a25e21b9c0e5013d0ce619c85fb0bf21b1c1b9919712462c4c48a83df0a5a439445b452da2c647042a18fc486e71b1c19c85f90bf60dcc8de8917067217ec2fc83730d8e14b44958d71080a1f8a296c52d06721b1c2a185f9186914b648b86c7067217e400485fb0d3231fc2a191a1221608647e2902b08ca3eec2968297185e3d3c2e387690e7a3eba63fc5fb0bf230ae2a18a20922f0ce42fd85f906e61b1c5438543116d1b1e19c85fb0bf21b1c5898923122a0f7c2a089170bf230ac48dc53f123530ae2fc8c2a9627434425990d8922f248c48a83df0bf2465c48b853f1525245e29f91ac922b17e400485fb010643242598611219a032a489c3df21911b1e19c85f90bf60dcc3638541114714fc48b46c78a7e228c36383390bf617e41b985410bf2468448d84650d3217ec00485f9162617e448982190b12245463f87690e7a16742e3891a96274694296919e91470ce42fd85f906e614fc2fc85fb10b3150445146c7867217ec2fc83730d8d1eee0098eb88d8f14fc2fc8541116914b634580830f6e3eec29690d71fda464c01444878a8e1a7a1b9c37521a10ce62438339124621648cd87bb0c2211b41b9808308ca2c4c5ce8ba1141a207c3634b13890e0ce442c87bb232e0dcc58989230c22465c2368393010611944fd8b0f10161b1e3638f5e924705e41f98531119f198435448598f760ce48cd8a63232e29241cd8aa290a314e446745e78742235219cc3390f76121c1b984650bce13248c688a5124e22dc7af89228bcf11943dd833910a2179c8c687e3925623ac1cb83a31196473c44645e788ca1eec19c885121fe11943dd833910a20e841c9892b18fa31a462f8b1702ee3f4c868858906aa314c14b87e30bcd214654f88b7154a2a6c54c81771fa643442988a97052e19a47a787e387821d8c1e4910886731eec243846d06e644bc264857b0a3615fc04184650672463c3f18851043246c442c912917412146264857f10a2)) (q (ReplayFast.packedGroup 6 0x2a7e7a78a9f1ee2394254fc3a1153d3dc62e78e17154a48945184f4f94c62e8c5d08a0d0b9e4892728c3a11541392663f83688e671ccc82242c9841a0b24334865d1c921a6c0048b2c987f10ec5f1400982ee14d40048d8d03d63dc42a7854b223d2cb632e8f070cd230fc5964e49859219743a3865d0cd2083463281eb0d3639160bb921b0a6931963348c3f06aa19a410681771ee214d42a7808321ae030490f4c3f921e0832596c3550cd208340bb8f710a6a153c04190d7016a0794821490f8a9a3dc2164c2c923f2243a594ca3f04322b3a589c7572285243e521890e949b3ff410642c987860b245268177157308340f59039078a066c0098fe5083529360bb8375878a29347d0820d02ee40e400991e507820f1417f8e3f004e00648e9837503ca152c908858308fa053429a86610719293610680c70a9e436486942c987861e7c1648bcf02ee0f0481c83c505561c441f6910f1f562b2a520d221059921fe2fc820d02ee290400c903885930b24106817707820f141e4829705fe1c442a783ed21a611947a787630f421a8433d867d16410b26106887f059217e4520c177231a0f041e28e490a96153c7e542c994822f54655830f03b308340bb83c1078a0a5c17f87110a9e0764869819b08ca02141648f4e90df42f431947fd8a8a39d23cfc17707820f6c1ee8711a3a608340bb90391c920064065846d0a96434a1f9ce7b1c8d05be1f9816f07810fc61f89112891b132c26180ca878708348e981770a9a0f0481c892321a60fc400c8b131c92486406543bd872e2ad2106c3c3041a324438883c3041a0ef46489203156a1e7c24691f9121d1e7e0bb87b7220912361e1820d18ae0ef429f8c3b10de1232388c34f06aa440c55a45018a723192106c5390a020d541a7820d07861c423a6c1ff1cb114068e9850107860ef429c853b185a05dc8fc91d51c720f0481c83c51c8a19941ee8e3f23ad1c468248a9a8deb38fc7ac4501841a0f0c38883bd121e0ef410691630a720f0c37a8c6b189605dc8ea86710a8e0f041e284d90cc20f2471f86a30f3e1d34280812f07191bd637a852118951f8e29c8b9c8e230d541a790f30ff90f0e1e1834f06aa30fc388910115711c465268b29041a30fc1e18355068a1f8c1cb8b0d09d613b438847e3878629341068c3f06aa1f8a594ca4d041a0ef461f83c306aa19743348f710a8a0e5c5868b2d0a7e446c5828f07165129361068c3f07860d3c1aa8a4d0cee0ef455f85890cd205dc7b885350a8a1194823471184321c447e84c999eda259a61fc3c3187e401c1068c9902ee19a429a8355072e14e429d880b243e2c0a64ccc3f200e290c0bb83c30cd214d47e9834f0cc6326428d9073243e47da64cc3c3187e3f4c2a28a43041a0d3c32e853923ee2a94783911b154130fe1e18669187e462c1e14c3f82ee39448ea4b278d1219ac4acc58f21450f0e4ac83c3041a30fc64c8397233e2c9a875ce9720fd30fe61f8c9923f243a261fc3bd193208341e181770f6e0f1414b83c1079238e44ac83a3072e2cb44c29223208a170c2e78c3f16513266106895907860e845bf4a01a1ca00a24acc3c31f5629e2487d18719311d9e3a785008d03085434043c3a40a47e4902820d07863eac0bb87b71c720f041e28767121e148429191f0921f05dc3db90eb121e0a5c1e481770f6e488c1cb83a3208a25642e185cf187e2802875c1770f6e19c410c853921d605dc3db9235072e0e8c2e185cf130230fc58a476782ee1edc14b853914922a5c54f85470b121d9a917cf6d12d9488e3c48787046a380c7a78e6108ca408a902d20522c6461e0bb84dd1fa60f0481c85350abe156c1f58019004e11f48c38fcea40b48141068539241b0e845bd520587863eac0bb83c5052e0f041e48539153e2a5c2a3920ca2c70f0c34e9163193305dc64c8fd2a2c70f0c34e848d82ee47541e083c51f42196c8b181b90a660dd40cd848d0d3547e68e981771c7240e41e28e3f23f132662af8fa098ff08841148028878714e41e149f5950a0e5c58046c78d8e27d261fce3f18fd263e4bc8397131d0f0e1de83c3041a05dc3db8e3916320e5c7188aa4986b0e8454243c3841a0ef429c81771c722e9c718834787422a92106d0d1078630d4106866910e621c40bb85350a7e487c61f420d841a30d49028abd077a32841e18a37043221cc64c81770f6e0f1471c9039165638fc1a3867d23f21c2c640420d986a2efc9028abd10e60f0c0bb839307820f1471c903916560fb471f820d0a7e30fc8c391d7a45e475a8fcc177078a083401383c107ba3f4c26e855b0a6a475c722847c94d329a45cb518b82ee0ef4334866306aa47547b88535200e156c2af90d7018202d490f847d232200548f280a30336055c911510b8d1a39927ddc5f9093530d629c83c28ec3137c7e443c3877a317c7dd920515460f0c8cf8b16878731d463e858902ee1d841e083c30cd20a5c7b885450ecd1d860bb885d10be0f241ee83db0a7630d472280cb08da418429a8c5309b21d843cf8eb08ecf47e43b385e49f77317c9028aa3174a217442f81770a7630d41c98b1706aa0f041e283ed230e3f2c2368e2921a50ef61de910b2316482c55a9237072e3eec5915237877a462c885920b242f441455a518ba42e442c1de8539173a482c8a4c3a11535442e1de90d19922) (ReplayFast.packedGroup 6 0x1e84359886ea53301446ec4f338aba3cca94bc3932119000e1758002a52b3ba4741c4a90a1d1b760dc8e828d8300bc07e818101ae11360b686dd00cd108e2528423089904c601a86c102614a161c68810a5070ca4119481fa50620dc02e805b002e0034293816502c604b40f192850a72207a942c3a12509208e4118868a52714e441b4a9f8182017c02e8a9f06aa0e32411c3a110454a461d087eea51f17bc23e528d80be01741c347b18a7214f43d8528b82fa14c2944c53910c1201e1cb8806a50f136c27f41cd81ae073474f8066a503005c0069280a50b14e442e5283906e14e43f9528182ca058c0f1812ca4fb1a14030805d09ba49f293fc5450f3149f62ae8518a4f7017c02e92798cce197c1c6527785220c941195275a44e084414b82e0a4e70284173506f8d1641ba938c309082949be35c806690e313d4432885d0a3a21c2564c5bf159149b672d82309f5b19e47d6473789421cda355c37b0d553cbe04e8f2e806f034c01b50418bea4102794c2fb1e5142a61bb90a8a4d700cc033420180860802934c32b0636032a933c22506d14996292900aa4c73ce42095261828e0d4c1b5525f81e63a8a92ec1f3249d496e0ee81ef1ec1103e187840e9ec3183c7b05259844a38c292bc46d0a5d49560878532a4a7493c3548417082a494617d8fdaa49f0fa41f380caa49b07cc20c524b8a9a15fa924c31f08251e663cc9044a48f012c0278196a48b02d405b8626a48703140638626a48301f40418498a47f01fc04185348287050c28a911b0a253f965ea8fe4a47b01fc04180b90e4e407a1adc139071905ce1908305052504ee1ad8029023e05cc270813aa4771a2c123918ea473038c051523782b6067a919c1eb1ed948961d0902aa337466c8b05223847e083a36ec6dd0d6d16f62de866aa44307ac0cf521f82b20a4a8d7c1c707fd3cd629785351e6a07040654bdba35e14e429f8bdaa4371a2c2e0521180e203da904c6010c1a0aea887d007221e00a2902c1b9032d480e0148173239104ee09d8110a3f30d5488551f18d1a48224bbcca712ed435e8f883a521ad47c652f83a3133546a68d48a92933b267453051ef83fa442a85ed0bd13d53f261a68fc8858f0a6416351e596f6147c5be51878a923e9a89ac1770335397e34491349bd301fc04083c49bb3020c8c34dd5824e397a6d0c1c70781367629c89d09b3336646f48da1058637626cccd99057e0b146ce4d999b320b046ea51d797aa414a507ca0d0a72283a8eac4ab0ad1474e33091ee92f705d44bd51b585ea0ada829c4dd20a5462e0f18418857307fc15c5187884e00a28b8cb4b0a462d1a099c0fb026545be22a8436a2c712dc28c515f85fe0aea573c6a31cae2b9a7c4c14122163e248a9c3030499450e183862aa23712d422e511388e2124a887c4e502ea443c8f98534a21f14bc298847d02ea38ba882c1710a61440e4d78539136544065788af50a462bfa87fc68b17aa19aa879c3cd15a92efe5df8ba4a1b3266c86bc3a112cd43362128fa0977f14e45df46d58daa0572863c9d5073e2eca85ec5392091428e1d189a0a093476c8b88a6282170e34085866aa08702d405983fe9fcb1a3489a4fd38be2181c1594123824600a27d4ca1b0a46285a7d0c35106a600a25eac35717a9057e09c815e9ee302d405b862a97ab0d640144991879e0f4c4c84ac9860a093252ac3a1219927ae52a8ac88a5b14b48b789eb073e2f527a7c68d09c20d643354f13a11a0e8459a4e519852454c5fa4e458282460c28b84df08b938fe5698ba49b0f027424b4d7f82820e1a645c12706dd31963348388986b3e3c2934bfda11a2cd45cac3a116730e4c57f4b35970e2cb65bd852316fd2ba60f2858095cf19e459a4ad3939e0e7c5514ad182e214d213acd8704ee09d41328d7e959b07848af4acb83720ffa296c52d15a5295e6c580751b4d25e652b839d12f1295652a91b5177d2b2655e896f074a299a55cc3cd1fc12a7e02e80bf07fe0e1a4c6c091033525ee272853092ef19cc6454963902626344bb4347868e2e9a409c97b12c5200e4098802952b0f6c7894a7189c611f22f1c4c90bc527be1d089ee94db119424b4a3d8012146c10681e51479294661a8b88947b05dc0cd8a3d091e1224526ce130f3d28f62c1820c9433285c28f8a18944b2ff45f74a15a08a1a5c1d0859690ff0e8443f4a118ce219dc59c49e5837a066243fc5cf17091e7e0bb85348e8f279456546c78432085c4b045e383ca160a1e1c5890bc507662e985cf1371002610681d9078619a432e869b001208340ec83c30cba1a6c33481eb1c8a17fa1e1c1d902ee1e7c55c43759c2e1ccc1e490c683b3076459681d90cba31943a341d9878607640bb887f06e90b26164839b07422942164cae714d507667d582c902ee0f0c71c83c120720f1452683c905560a5c71f808524662a7c29f81d90d8e29c4508878924461bec56490c31479284633890451f52170c1d0828f12e91b1e0bb83c520720aac1e08a6d172a1c441cb83ed15d107661648fab02ee0f0c1e083c9078a0a5c5268085153e14fc2e78a1103b2385c56641d98b9e05dc1e2903905560f041e483c31c2e0764512871107da1b1a0ecc177078a0a5c1e1830f244a076454a4a118b9e28545358bd11422430c87f904494e30e845684a158b9e385c53892251429)))) (q (q (q (ReplayFast.packedGroup 6 0xd4981851b022619b41d6842308360584710828b070a212c69943ad806a146c08986570cb64bf40b18167075a07c40f690e925ba143c80792511c521052211c51b0cae196c0f8814f0a2a43a208ac66d04f609fc699841b06c607c48464035a60619b4498806f158610fc3c1844508fe009c20e842708a2359c6b584230e6a00d413d8d3306c613b453a40358d864c0c3368d3f17fa1ed40a7879306c6347408d81151a6600d402b823319d60b546a5445182e624c4038806f15861e0c222841d04aa176470f8283051616943da83631a46347c69482eb08a21ce473b823d072e47a23dac65d0cda1ed25fecd3f0a36195c32e865b1a0e14541c6837b261e2c82561c93100e24c0c32e866d1586358c70f82831a4e0d8c3dac7b51506297c885902a958719b42778bf3241a29d2499cbe902322402498c51b0226058c276879290970d8c84647b58cda4c3c55847938cda45ac0a0930f18a502263618088826706c4099476b8cda4444561463d8cda2ff2205c66d12622aa21d6d2fb0f6905ce205885b08164c0c499851b0cae196c3c9884b25f60eb43b58d0d01964c4c289857d0af6053c31e81729a1b07742aa857c8ed71544263857a875b146c32e807f0102003c0108e73088a358c6868d4b1aba13bc1d6876aa627102c2a4884a953f19b45f98a830232242a425d30f09da314a3c9c51b1266102c3c99311153e0fd42a6851b1d064c0c2be910d0af6079421f863d0f6a358c92f84ef10952a7e28d840b0f263a0c32b8a9f26264c5618383fea627146c2058e831266197432d8de907d62b7406553119d06195c32e865b25f6460c73285530aa20c0c7e783fe8f27146c2058e83126619b498387eb0f254c3e33691e526130e8453b53078cba02ec6f483f89d0707740e3857c97fb2ff455847939ec21e4a5fecc53023224d2205d3031266146c08986570cb643a497d840b0bae39cc74185130a2a446c7ce84b5004a058497f80cb1ec2146c87492ff096a1c9c5fe81e3239a0f6c0be4bfd8cae19743368305060e0e245fe4e83a1d2146c32b865b1d0612e49855297872e423286dc39717e53a0e499851b21d2102c73990e9027e146c97d80cb1d062cd418391cc9d0743a40a091010cda4a5a739c6570cb6008405e90db0a2a0504807440ba1d224cc28d81130cb639cc7b68d1d166a48fc205930925f64c3474180ca88170c846ab840b260d39ce12a92ff200e4c3494a8173029e0c0418283071a0e352c69f8e731ab94a5697f92fb0cae196c94a80caa60f0c1c6ae49338a364c1c2678932a60f4c1c038851b022619b487492dd17f94c1e0f68f6ca6071a549814e83a5f6195c32d93071d054c3634c91bb25f6195c32d8e2b01964c2e25b850ea61304fc97f8160a60f031c34c84ab1c554c1656680cb03820662981c4ed17e54c065f585cf17e14bfe32b865b037606dc28952fd83c6059a631d2fd0b96173c63152fd98ce171c6375027822619b48de902710bd4bee32b865b00ba018428a52f98642090c1494931823224c2624cc490cda31364b38119111131264d78beb0ba62fca499c1ef0b0524be33689331556046462648498cda24bc553811918911ed633688490f6a04643fa52f78cda2e64532811911d90ece1a482990765485690a86a0a5eb0aa4158822ea18306ec0da90c0a5e70c243b142078606081a978c3e51ea14bbe1ef8414a5db0fbc3b450a58a6a42942974fe59fca00a2975c3e5209a4ba620b841524a312e492852e788ea434a2b3c6850ace1aa26d0c1c11b414b9629f89f08e0b036417481f900620afc13583130e0a086a971c68d028214523b3c4db0cf63ac42a3851d0ecd48e601f9238a5c3012424552df87a60d2c1d752dd8282058a96ac4b925a94b6e2648492a5b30ddc179823c98cb19846325249819e01927cdc30105753c06123828e9df3493c3544e1b8af603cc2be4e159c2a34240c48cd29c2b06140c08cd49433189c77c8628870b01742c1857d08363e6c780857d0b0612ac0a0805d038a385420d8417070a0f9491f865b0cca03bc0078e1b00e51f9e50c87e69c2b03bc70a8021002a032c03983e124913c0620d805d0b0615f48078f9a9c373c5c13f828b0b82386a068c0d1031200d478081d2a5af00c403352d5860e189a969cfed05654b460df83bb021d3a7e74f8064a59f00b403352cd8166031c26952cb86960ec2964c1c102f94b1e1c18412853707e415f829a9f8f17e42fa8fc69d0303b420d42fd81be3a02102c20505fa092a962c22d1de24b0e1a6804d06d51086318842107854b062fd82e0a57f1534298517d860a094256ec54b22fa14ba530ca6115ba0e845234a6187360e5c53052bd861218d295dc14102c94ae6302878ca56f0e241c6829307c20cc478d52b5a3de2f5488552b3893e12fa958cfa1005204841b551ef8b1e115c2e047a38d0e1e8a7c4c34d23de3e223d1c34d1cb60f943d1838aa55f19cc34f52ad84223c727fbcff70d454aae33486630a253f263368fc896272c4c6cb50359f5e21bc3ab83c90ee640d2954c247243612dc31382fb254f0f8420a52a59c8e40ce8199146a547091c1c344f98b9613e2950c387029e104a94fc04f1df94a760ed83e308254a6e1e49270a4eb11ec2974e97860a0a3a437cfe11d2e391a3b1c5890eb61d8c93a859c8f4319c420b83c90d42) (ReplayFast.packedGroup 6 0x102c09980350d32192c0538d72881707c429340a78cae197419f80a703c606c420582471d4a0e32205c92f18c6171c205433f8cda2aa42e78aae836f38347234133806a021c0db8133067e0d8c39b815106e234fc277878b19fa0de469247379892409c01a8087036e04cc19f83630cae19740a8815b08a2359c39b838d15fd1cde078865d0cb6017c3c587371efe38a47c74d67996e34b467e827701b635767818d3981f639fc09a473780c23fbc3c584591fbe3dfa228cd6f1a66341c66680fb026a036c71986bb0e6e49ac2288d66989300d404381b702660cfc0ad813307460e841cb8035010e06dc19f8363189234e413c8cb71a5a036c78186b50d9e387c0a88cfc9a731974336910b15e22b6c0f19110989319b44d7899b03c6313219fc363022635cc6b692fb1a5e3884664827701b63c0c35a8e851a720e5c19f8e7718910cfe6b98e21199209dc97f80f104f234f47728d4901020bd489d930d067e3f5420892d91ab534e60898a9f03c64b74377cb39170d04ce0db8087006a33fc0998d730cda1bbc33687f08267196c91f8cff006a021c0db866d02661bbe53d86591a06422c377865d0d3219b48908a7523760ccc3058a5f1fbe2b341cd8f7f2221340e3368a7b0b8e29f2099c0871ade00d40db86ef04aa05440ad8d07199a03ec06d8f030d6a1b3c09a813306e234fc6ae4cff8cda2a0a4b8caa3109314943f5c53915791bbe3368a8301e2044c33686ef1ae64bfc43289710f824c32377c0f10226195c32e86990cda196c29286ef12c63dfc73281b905f207d4729834100be46f47708e2b096e3e3a377c65d0cda10440f18f7f0dde0e744b346efa1ee19b488841b7836e0a063368a76836f06dc0ddcc530c7a079429c8c80836f0e840538363006a06c40db841117324bdc0f28539175106de32b865d07160e240a882791a5d029e42582f30232029c1d181e3111d029e0f1863c810f029c0db8411010e06ec14082f3a18e0e84851428186c6195c32e8287050233f41c68d1f03620dec59041bb8cae19743368ab114ca29541cd8281071a292a043c1b70822029c07880350cda05440a78d6d1992036c01780871562299452a83a5050e0a040328d2f1a7a1adc3738fe9057a3ca2043c2f9006a19b41b18d2f050e3af4425822d12c6339c08c82bd0706021c1318d3c836f029c07880350cda06ec0a8814f036e35b466480db05e60d8c6978287109608b408c82bd05ae01d467342f39ab6195c32e866d0fee0bcc525838905020bdc76d896d093a09b46978fef1fd607f411885a51aca014479e8d6085e719b4558839d06ee25b41408d3c8377195c32e866d071606ec5588a4b073a13bc140896c8377197432b838b03622c842778395050227520d8c39707422c2c570811903c62332053c84905020a1c145825501e200d4089865d2216029c6b692fb1a7a058c6648d2f201e036c76783630d6a1adc74286e721523fa46ad82bd08220be484b8fdf0c1e0cfa053c849050219748858287051609540a88d3f09de06ec20283330bb2169405381b105e6347c7458cfe85e70bcc37741b1815206c43778cfe8377212414081510cba442c29281130cda1fac0dd46ef847a1bbc7428e330d6a3cac6588d051f9a33f2053cd391a06029c65f44ef89de34e41bd8d02a223291408c88c69cf7012c24b41bb81e2195c32d863f0bb216cc28c9251037646f40fa4d3f81e2195c336865b0372104498382f90fd6032c20089318aca458a432c6570cda19744b18e6500be3dfc9888e771cf5212631f85de89df0de41bb8cfe806b044c28d8035070a34fc43288491cee24c40a084eea1ef19b487b91e1154543de8ef866d21b729241ce896aa0570e8c89849318226146c73b8e7b03da4bfc76484ef8cda423449884ee9d93195c32d85130a2a12d432e8f7f07c248fc0654e7ba5fe19b44b181f5028203ac0b14e778cae1974336865b237a078c0f0896302823dfc73291830a2a0c0c25a9304909334fc1c280350cda212c739884903c627ac29190c6909300d44258d3f1091219669f851b25f621944344e738cda445c54b48499092148c31e4d5381b603646a94e1f81f604d269fc38503de07c401a851b0cba19b469f896326223dfa6a5cc69042e273a69fc38503ca07c401a866d0c7a295497b4d0d8cda258a1c2c51b02260e140b34bfd80a23b242224ac385ae08b21fec66d152e05045244385806a044c1fe8384909719b44e28c5307462a5a3c9c3a313010e1628d81610cda1e4c1c290e9211a0504277d101072a0e5c4e743fd806a4c0c28d811309de1e140cf89310b060ff46898d6309de146c08986990cda1e143da85df033e24c42c183fd0c92349c4258cde9267062410949318cda423408c90f71265212e0c482e704251ed63368043046207fc11686990f0a388417147398cda315c4e3821715311cd693491a4894f122407484a709a513b60f5857c875b39ec2cd4173872e2a6a08ac1bd23423cc201ac03502e64c0c28d81130cba19b41d684ed00e21ce484690e9022a17642db8e1f0516442c20d9101029e0d8c68f837b19f90456089851b09da1ce40378783022a358c27787348e7307c41c281608e6b1974336908d21d2442c86d910089db146c089866d25fa059c0f8908d21d24b748808397153d11466b180510f05108e145841a875b)) (q (ReplayFast.packedGroup 6 0x3b408986570cba1a6433681610a4a045c732827f0f0a01cc0cf8045093635c208bc1c701da016c32e81171f6e37a42ad8a94822f15943e0924e81f700dc01a81130cda299420b80fb02c2045c0ae40fb85f219b43fb81130cb603ec0cc88b91c2a039c78d8133896214d207dc1c70792151401a81130cda06f41ec83e51e622acc0cf879901ce03ea08bc1c705f20f2433687f50fee151407680cb01f61e6455985570a4d03ee33687f50fee1a642e18e2b067d029e2bf8c34806f00d40998037014e06ec0ea811701f6149411e8a9f03c62ce45df40fb806a04cc01b80a70376075408b8363204e044c32e92ff25f634bc07d845109de10547bf8d5b10ca2bac1bb827d1a7911460f081ed174a046447b40fb83764bec97f8035026600dc0ea8117204e044c202839308a203ec277811903c203ac96e88d4822f409c3368aa3159e1bbc06681ef03c207b407580e5157a23045378737022e35b46aa8cc919ce12f4187831100ca1dae76386e88ddf19b43ff86ef14de1cdc97f84ef08a11cde33689708ddf19b455181f10fd507560dd8037204e04cc33681d50ffe1e2c01a8133006e06ec0ea86ef0cda29bc55187371092114239bc0370376075433687ff204e1cda377c66d154607bc3f544519aaa101c6ad41d5806e11440dd902703aa24ac07d81f108a714f462f40fb86c606ec05380370266195c32e866d174a45ac1c9839f01f62b4a0eac85d0cae197433681e103c607545d2916b1ec22b4c73281411efe090c2294451837600dc81386570cba04642288877129207840f181d50ed63d8473281411efe0c14229c3ff07ce3f3a228c11906c61a640dd80a70b8600dc32d853909e2168c3aa875108a20f0c2328f2323ea24fc24b81910a69114608c8363026606ec0538037204e195c32e84510f8a254422988f707260e7c46a889701f739940a0827d050603ea229c41503da076c95c445183c6114c1c9882d08a22f3a229c1e10cae197422986ef159a3bcc02f92848ddf1974303830522162cda229c65b0c0a12dc25c8f8f166d06ee01b81ba88a3181c3028acc814f04cc01b803519fe0d8c0538d7302b605442288393153e078c5c340a78d32192c67f845302b635b40538d5488a71a64325845304ee309460a8a9f137642bc0f18293048e1bba229ccc7197a029e3178c24806f19b40538453006e297a3c6c66d14bd102e2a28e048077298c29c8a66806f114c09980350cda0e6c01b862d0076291411ec5df0bb224dc0a88d6d1aaa038411e403b806e18b41cd83a508a604cc01a86570cba19b42058a5514960cfc6b9815100760e32205c66d026a291432b865d1cca050401d41358cda259a01dc035048e340c01d403787360e942298133006a1a6433680370c962abc560897514a644840a0803b9ae6056c2288211052900de229866d14ee0e6c229866d148a04cc053875b07360e9422986570cba39940a08f7f00be090c13e8283081603ec01d8037197a34046a98d3900c903ee65b8d530f1900de34c82e70cda1eac07d81350da238cc36186bb213600dc65647ab9a0a32c40708f030d6e1b0c3d5440b837201f4072840b1e911eae34c866d05ce334401bc037058a4b923c6ccb71aba33f23adc6570cba19b44b185db0b6a3992229c4530742029c09986990eb6170c3258b848eb7114c1d183a1072e0d8c05381330cae197434c875b1732267c56f8821174639940a08f7f0c960c0c13e82830f1a32dc67e80cd1ab91d6e3ad84530742029c099803502261a6408c87ab165e24bc179882325ee2ec40f081d50c96175c7b08bad176a161c4984b2f87420e5c56d492f8226029c1d081190f56195c32e8e651efe0c0c497878c8f5746f43d5492f83c2239a3adc3a1072e029c32b865d0eb5114e1d08397014e195c32e84530eb72eac5728829173a39947bf8119060623c40f0878c88a718b41d183a1072e0d8c05386570cba173c2298b99133e2b7c4108e6502823dfc181892f0f1a01c42284453806a0d8c2e7862d0746046c29c84f10b461d6c3c791b7165e35b46b98d2f1ac2177c02887830512114a597c3a1072e0d8c053866d02a2056c228893715c214948cd49378cae1974497838c88a735942298cc8926319cc32b865d208a385c3c783c90ebe0e240d8c2370b55029e0538133082a06e432b865d03e207b40d88e6502820f841f2805f1d92195c32e8e650372196c3c6807f003e003c00e8021010602f43938c350b7e419a3c6c6570cba399402f814103720f9c06541b183da029c09984150f8206c434c85c30c961e34681839712611e360dc865921160c1c06584591c521e32498cfd51fae2cba497c5df1007091c2ec478d8cae196c73641b1814e04cc20a81b9079200d432e866d1c2e06c4401878d00fe020405d90a08f1b04cc3c5c41503da1cde0dc84ef8f1a102e32b865b0186102c714930a881705441f3c0c30cae196c7149162836307b40dc86570cb60f9c0d881510f82102c49880ca8817195c32d80610d4e14620d8c6570cb61a9c289850f201e12dc77940a7826610540dc83c9006a19b42058d6d1aaa029c2e181b11c2e07c40f681e3103e13bc3e08f6089df19b45598c55023224da0d8c5df0bb2038420580350cda08f40d88a76847b169412a86570cba0dc41238d3d071a0bac11e814f1d0a332435a8f02814f) (ReplayFast.packedGroup 6 0x1eae6d788330a7220e2282c3a11041065e03e807f032e1f0c2828d8e8f1b1e342a085430a7a21146d7884e8f1b1ecc29f85390f5e36bc3dc429b801e007c941823081c3038414d478b817a48f23adc5f71e191cde76091648dff091c14946ef8f8e150442f4183830636a2348cd951b7606146d643f9817602e41fc438f8cc60e3a31ec0bd0176020c040901c8c5f091c2e0866707110fe63e083f88a0f020403f8f948a0b1f9443e8299103112f61128c8a881b103446f853911b9103629e854116b50e1601284e3050b14d4964852e850323e47f088f284f32e6c29e88ea847b3f1482841bb913e24aa0d4c49b092e10e42328f98827f00a40bd91c8826b11b42a5852e8263039c050411b9c623e4402692f481f714841c24037806a044c01b80fb06c604fc1cb83a1026a046c09881a903762bc2098cb991096312c58584171eda0f941e48c5118aa173c70b411b826a03ec09f83a307420e5c1b18037006a04640988b7d006a00dc07d8363027e0e5c1d18135023204c4089841705f2046c40788cd101a06640df85391da60a0458d411b826a00dc01a80fb06c604fc1cb83a3023204c447f8037082e0f941ec8135097a0c947b683c9006a03ec1b1813f072e0e8c08c813102360c2408991bd033e06640428169081a09e4687823d1a5909e619883250cb2195c32e86990cb609e414282870092378c95b80a308da17c429792a90a8a152c2828c87229a3212282c5cf0f3214e4641440d946610345b4423d81be0e8c1d0823d0d22173c6438b670d423b0475b423d9a660a2c65b8539047912f601b8417079200d407d8363027e0e5c1d18135023204c40898983111e0f641f28199132a275c0b48eb708a319c468d41d58f4a1a82098c1131dba1144098888503aa2612228cedd03760f9e29c8af4826b03ec09f83a3074200dc089841b026a476c4d0811908a2067c4434135806e044c20d80fb027e0e841b18397026a2df211ece9f03a504d620d865d0d323b7411e910b026a0f9c123864b1a66348c696862f1fae2f1211ec66d22d614e4571413f806e08f409f841b17663b745df44518cda1bbc4b1413f827e2fca0d4c13121ed04fe184823d01f60d8c01b81130cae114409f8279050a05740d4863d1766067c0cc8417064a02140b481bd079228d48d08b6b081b0b3437f8eb68353044c142815d02ce0a1c13c86590cae3b7428385050b8206a46ba8c0c835330548578b871eda309209fc0fb06c600d4697845104aa046408d823d006e044c0d481990c7a103409f41a99a5a343c06f825503520dc41d487190dc214e40e941a9827e2c840de84bc827f343c12a8edd027e12f40a98505196e34c40d48eca897b057467e827f06f6347a228c0fb02320d8c01b80350226114425e8edd0e6e0e5446a81d516551cde76e889713b207560cf87371a1e34bc696856f1a621e140ea47378cda2b0a25ec9d5072a2c82228c23d204e03ec1b18037006a044c33681310c7a21a45d9819f082e0f8c07382f901962b0c69785270503152c2bf413186e2044c0a0815d01da1ed403987851a1e34b467e804519ae349c2428130847b03ec01b8113073e08f41408451023210340cf84bd13aa1bbe0a0878502b912f601b811301f60e7c11e828108a2046420684bd06c6343c2048d25006a067c0739027037621a4697852709df38a42bf44bd850200dc08980fb073e08f42288119081a067c0738405204e195c32e869907ce388443489d502ce057413c82870a4e04f41c4857f05f238ac85944518cda314c0dd8ad2881b044c31e81bb112d0a0611e80fb06c600dc140811307ce30021fecd4d0f06353a1f3c6570cba39940a0815d04f61ed2140cd23081a343a11ec0fb0726101401b866d164245ac76e813f8a722caa07dc66d01f62ac401b866d1dba04fa0ddc6570cba39940a0827f02b904fe55e866d022f14e455140fb850219b453d803701f61a6433681170b86173c3258a80822f106c08986990cda045c4b1814102ba1ed43c2875b1a66067c1738ceb1266347208bc41b0cda045c6ab8d1d081a297a08bc135083619b408b8a5e826b195c32e8e6502820a0c0ae40fb806e044c33680fb080a0e6c09a816702ba0ff41408525028214e48b04135874a04d432b865d0cda09fc08b8e6514ed045e1cd866d148903ee01b803501f6045c0dd878d01da016c32b865b082e0be411e806f1eda0c94145813f07ce01fc065845102a6143c6b984591a05114632b865b22c50f9e2bf81130cda06643578e15117a22ec87c8d74827f044c32b86990cda196c09f81bf0a3206643c186af0936385419fc8b50a7e22da11ec417022619b411e83e3037e06643c28e15225508f620b82f901da016c32b865b0f82032c1f384b71dcd06ee076805b0afe19b432d87f7152e2aa45328aa7082e06ec17c8d75051625b41ce8a4b209a0f8c88c80cb0f121d5c297846d08f22a24556843b20a1045e01b80fb0afe00d4089816702ba045c29341bb8cda2aa419f85d3245d045e02e866d028204fc807811707920be43c681bb14f6174c64c9120837715fc3368a791aea06ec70b8a84837718fc2ef85d90662187406541178cda06ea07dc037022603ec08b816703ab14140ae41178cda045c0ddc41714bd045e076805b0cda045c3f68e28822f0be407681170282403c2ad8f1a822f))) (q (q (ReplayFast.packedGroup 6 0x18c005862d02da128c9288d3080370b5c005866d065218fc699801b00ae33bc0d1c0470259015e3368a9f2162174c447401b85ae34a4316831d065e002c03180d701fe006c693841f006612841688d2100fa014c32e817f0322065468583c519de03f403381ad0d6e349402b81b90dba347c3078eda8037128416b807d009605b42238f43003605fc0c8819524a2342c6778d3101fa00bc0d7844c82db19b423f809d097e04b43a28cef0d7200bc03340ff85ae01b206bc2d701b601b63208d2c80c70ca418e832d00c6035c0678d0f1d7a3352031c0630c820ca418e832d057a01b46968d5f1d7a0b3c0288ce5109e02ae83c900480db018c005866d057a03fc0b6806d1a26337c03a817f031242d467a406d86520b3c42782bd00a2111c23f806d200a3352036c66d0652014411881fd00320b3c427844708fe002c15e862d00da42d48028ccf005e019c35f8729097e068c05586c119a501b6194884f088e11fc15e817f033601d466c81a30e8a1ae4131806c834718b437884bf19d212740e081b282db19b46878d2719ae01d40bf818919de013c09640ff80c60b5c693804b0882018c16b8d270096002c336862d1a5603fc033802f19de04b404e843e81ff127c35f8729097e11fc21f40638c820ca418e832d057a18b401981b500c60b5c69680670d721afc3a280ff03ea34aa07fc2d71a5a002c31687290de234c42958d0b034619b403386c10d6a1aec67786db0dc6011c096817f05fa05b469780ff029a33f2031c2bd065a0c741948641036a00cc005866d0c5a018c6728cd700ce1afc39486f119d207d4671852b19a6066c0d186c1216a333a0fac4812565018e00582bd006607d40318d2c83eb00cc336806700ea1adc0bf81890d8642d401c8cf8836b00cc6878d171d7a3354031c063007106ce336832f0bf63b84771807d02230a6c1724063a4de1b12005c111063a008c19486570cba018c080832d0cda258c1c6824d0b4a0dc4081800b0dae18b43208ac9026e33f46858d2d1a523a1c2508f3d0db2349c39488171c7504de336826d21b21d92088c3290cae19740318101065a19b44b1838b06e2047c081800b0dae00940088017003a0cbc2fd80db01ae033c0888cfb1a12343c743803104da38cc35d806a82233f7c0dc815703ea131c2bd8ce5088a12c424980a081f307dc1be40638016018c32e865b01f204dc08881b502b903e63368329065a06cc196832901f219b436b800b0b320c7400b801d1dc21b443728025002218b41388d2d093a195c32d84451a4e49ac35f8729097e1304240856b1a56149c25884af0a3109c632d832d065203e433686d70016166418e8017003a3b8436886e5093a195c19785fb0c5a00c439c863f04e2019c25b86bf0a321ca476b85268ecb19b460a89bb042e2a0a39cc00b0652166418e8017003a3b843688025002211146af8ff30c7e35ba372c66d057a029406d80d7019e33e468b8ce502a20b446828d4712c60dc473c86cf1a5a09b437246d1802e007432b865b0eca3bac26391330a4d1666005806306520cb42cc45a7898e43a22ccc66d0366058a2b8c57113d5002e1948011065e01cc005456d8cda15b42cc851d0a422a8a2ccc56d0cda169c39c456d8ada1ce428f8c91042e27622b6c51d0a42352a213c6570cba19b4422425d8cda35b42b689ea843b195c32e838c836704e44b1400b865a0ca40058cc70c92333433686d7196e00440128445198216645c08c15074a26d202acfdf0715002e0088025088a109c19683291a1a04e4658805506e219b436b8cb701f2005c00e8023057a330401e863f199a16649288ccb036639e436886c30dce00e465682d1197601e40fc800b043a107c12e8cc3159232e2213ccb501be0cb41948d0d06e20cbc07c831d0c5a209c0808103023e32c465981ab1cf21b6439484271996047c416810101be005c00e86570cba19b425f849d0196071c1c58962905b0094008847f088e028466084851959209e25d8329065a0cbc2fd88270c7e09c2413ccb5097615fc665856f0cda27aa2d3c51f1579109e251802500221bc425f847f0142111c66a84851a2509c600b801d0cba196c71581c503820442022c5fb0cda0ca41979075087e01144168445004e00942138f3f1b0e04b43c185fb1b0e0084013847f06520c74316889f1dc21274305824d0b4e09c406d84bf0e8a1ae496b8067005e33ba2d3c66d199a330c6578cb90b4e209a44fc5fb092e0b446c3865d10460e12138c66d1ade34b467c8271111f31344d7482d887e41d432e866d065e0c742fd8013001e014404d82e5092e12cc2f780cb105a3e6a022c04500e521f6172884f225921de7fa8fef05c921a632e865b0a4e30d48038f111efd213e01380151dbd212e1b88962909319046af4845871a258a416cda1067109de4168dd304ee35e2416c26d04de360a413cbed120a046453e4823878a06fc1df48198a7214f4446480f8f16032a086c10d02f91fde1e790f28feb285c2a088a08fe319ec8ff47eb888a109c24b47e5804e11123e6c5410a8630ba3d7c3a10f99141628287af0f871e343dcc12723791ed61d087f08a0b01fc282807d001e00743dc819b025914163dc801d001e04b40f281e30fe221043da85390a091ee63d791bd0f191ed61d088268f67020c0408eec8f5f210441e85cf1075) (ReplayFast.packedGroup 6 0x17f4173429d861e103c39586328537020c02f83050ff109c604184b11fb106860d08da31b360afc6cf426f8b1a1762135c5fb0bfa134a133c0f51c4906161a4821907660a64861818506c9097614c92de84a327940ae41f9838e15a20fac5f7055217c20e7c4751e3106ee0dd854108a507162fa85fd041906d6074809e836717f46c341af8cce197c1c441ad860e3f720d0c1a11bd60b0c6ed41a1858a0b046eb4195837e48120b6c489091600548cc41458bfa126a09bd0ad1fae42bc61240ff85d203fa099ce0909a502ae17a80aa823b0184065802108b903fe15f831481fb03b476d40fb884a427a035c0f500d5037e2dc85bc81b712e4826406b85f63a8a002c6f31d0a1cec35a844f000a01aa06bc309051d02b67f682ba81570b3c19e40a78386051a050c26b12b502460fc82ef04b608ea043c05b01da032a03bc1a705da02b203ac1fd04f60932032c0db00c9019e18084b30bde01a423e8027210a0ad2031c27f0f7601ca02bc5b10b590156048819e807f1a1c1f78603211d00de4e883cd132500d65998bc907962dd2015c02b15ca0f4c5a0402b879e0f3456c401b84a2188c14a400b828a1a3428940078c7e0ca40038035001632e401b8cc9199a1a5413289ba801700d40038037199200ac65a832d0652343432b865d065e0c7402f800b0c92333428292950b4e3bcc02a400b80be00dc0158007006a32d419683291a1a002c197831d0bf6006c1248ac9007d006e664866d0cb621dc7f7807d00ae32dc0b1886500362b74779403f806a001c01b8cc9198600ac65a8329065a018c666860b0d2a00fc0d992ff1801018e6648cc30cae196c01f8087195e052428a930f180100fe33684f509f643a465881e5029232bc54f851f209100de01a8007065a0ca40158cb51a1a195c32e815702a232bc1c6838b00be06e40d98063006e13d403a8cc309ea00fc65840638cae19740a8838d00be15e42548868807f13f42938575199500d63368329065a258c01f802b0cda0ca4196806300ee053c0338ced006a346203bc063065200fc02d86570cba0cbc2fd8161071a0e2c05581b903661e140398fc305ca004c06b406386520dc401f802b0016195c32e85fb02b6054c67d838d071602ac3c28d0f19da0b940cf8fe31a12385474386cd023900fe194832f1f6100ae3368329065a212c0e4802b007e05741968329000e00fc0158cb10c82331c686806300be002c32b865d065e17ec1c580770142037c43b40a184922b2203bc6570cba00ac19683291a1a0e2c031832d06523434320807700be072405381c70141037e0d280df0cda01f40d1819302fe32cc74386d30dc2073c714856f199500fe03b815906520cb433689630652018c05580770056190402f81c90016195c32e865b065e17ec1c58073002600fc56482e5033e3f8c05381c7026606ca053c65b014d035e305920907da06ca055c04300f100ae03b8063000e0ca418e832d057a054c686814d070632bc65f8409034e02ac65b8ebd00f232b40158f44815719b41b1896504de18fc66640778c8207242c1806300be01dc0559101028243a2055c1c90b060ca41968d0d04ba04f4050c4b9036501de03b8329065e07247d8816080ef072403b816480eb12dc03a40798cda07f41184075959216fc0138462806b00d44f540638392195c32e8329065e0cb4031805d00ea343409e8141036602f403b83890a4e131c277407780ba0cb419480071a1a04f40d98141039219b466480670b4e15c466340758392018c1968329065e054c033805d025e195c32e866d12c627ac09e8141071206cc1e4807505e629da03ac66d00ea41243b3860f0a5901d605e866d00ea1d9c7b0852c80eb19b471f40358cda00d407d851d1c7d019e02e85830afa131c0e281b280c70ca4196842680af06540d140458282149a00dc56d05e639ca003c00706520cb409b400780ce036c194801b008a0b3c427866d0536018c18e862d00ae01d40038cdf24d61afc39484bf093a128c2508ce921223f6a003c05700360114336832900a208c40fe8cd90bf6019c25d82cf109e111c24b801901b60a6c031832f063a18fc2598ceb1de606cc7ef826719a206840038cdc80eb11fc221847f19b6337c019848119c618fc2598ceb08fa18047f78f1f19b233840fd82ef05e1015e033832900360114167884f0cda002c15e807700f2121403a817f216a33d431f80571ac501e606d900480ef036c02880aa80cf0ca400d8045059e17ec43e806680db033c8024067803601b415e80cf200a006c033806d8c823392033c47f0652006c02282cf109e002c15e806d00ce01dc241884880ef19b46b486491ad601d40bf90b500ae33da033c66d0cb6019c0bf807480db00b416782bd0bc218047f7863f0c8234ec6b78d4703f60bbc133829d0dee4922033c47d23e6031c19c928a808b01b400d8cd7019e0af480284851a4e12ec31f80448037006c07f80d705ae0b44690807900c60cbc18e80a102fe06440ca8d0b19de00bc07e806100fa014c25b925100ce3d247798fdf1a621ad40d08cfd1a4a128c36786db015a01dc1e88e788143006c03080ff01ae0b5c1688d2100f201f40318053001619b4194831d034633bc01780a1002612dc9288ac91e9234c468f80670342128c1778e7081430cbc050801b00c203fc06b82d700fa)) (q (ReplayFast.packedGroup 6 0xe945704433810610cc32449a58cd6261e27284e3005123de46a8b31130e0e9457248d591aa277c1cc8bc691ab0e741cd89a4910b221446a88c5073a23da46ac399074a2352442c885112e0e6c44349ad808608c2219c4331f9126ae8d48b969353147c29189d2933b279c4b0830f1351226613688989333185c2f746c58d8a1aa207bc07103de03da4cacb85184a25de1d08a8089230aa42484973844a0dba4b8c4b3251d0ee604090ca821b06fc1dc810c92db171c339823c92cb0f7c1df495ba2a23d4c8e5493f80e602d412549378a8614fc47e493397ba150c481493189ba144a48dd1c30a82246a497c479125517a633285e90a6924ae2a58532924700bc44c48ef86de0dac11287851dfe02cc6ea8f2491d703d426a48e3882a497420d48df8992192c24b80e711bb125c8498492917712ec92548b9a31223da450c6870a9a1aa244fc51b02c1223e3fb8b5681d703ac77f487d8d0a154c354900b0372118a005c555001521de03e82de90d3174c5c0486595da0e744d545e78bce22ba427c21f044e00a2425c0bb07fd033e067901890930f2c9654847a2422a0a422cc61125909e613c85410a7223ba416d1951519209e4ce83a12345205e264864a8f771eec53f47f98a9244323ddc8e302322d7a01ac4dd006a14ba3bfc4dd0aba42dc3428f310a2514465308a68806b13747d38f310a2100ae0158034835b2e0453d83a1182902b6331865d0cd202b2084c109014d03ce07981ac8db33b4436c44878cf6121a1c2c47107091bce33286f28eef129483d477189423c2a3a6c2d50e99018e07680628ecb1a9c96a47478bf24b6a3a2c0cf259d1cee19692c08e731a248f7472b84b242a2100c05b04011ca626e8f348def3984573410b86b2042a379c4e323a51bc633889768dcb158c49146e386ae4392233ce2d08ce125a36ec66121711b6e18484bb0c691b66704820c8a5319a433091ad0a5238d236bc249041d1b4e0f281988da33ecc7bb46cfa57a106a366c1e50afd1b1670d857d0af606b625681ac8d83496c89346bf9c36134c2bd45cb861e172c3bb91408d4b10fc73d84448d3308647d746558e8e43d44b983a514d5192617492b08c831864065463f8c32032c2b18ef88c733cd423c80cb0c6f157c882437d861a0df2311c58d0b220aea2f7c5f1060218a22dfc04f0889035e11b80d686cb0d241b245bd82ee40e22d9c28d0b630c0c1294401837e10022d6d2e90d51169e29e88a48b330f641aa8f7e8af30f7c97491ac8aeb15748c2456f86961df22b3c55d209d15461088c8a8a3b396c78e81291de1142e10c87570e1a43f42ce44fd839e19947c044fb879a3ac2204ce7d1dd909961328408876b12e40e3819b00fe13ec28e911f076912fe2958496876b3b541da86590cae197434c851d097e13ec18386a7033601fc25c84fd0a563c3c0bb8eaf0836071c19892690bbe383c285921a89fb3b5403f86a7038e0c1c25c852b02ee3c3c20d833124d2177c7078e41004e463a1dac307038e1a9c0cd83b509f913be2e78c28898348745f843b58a3a12fc0e386a7033613ec0cf810302d201fc1e484b90a8a0f6429483b503f213bc34d868b098219ac1a2837f069a447c20d8309066203b407a92690b06177c28d822d0aa2159c13289e703b227722b3c40913ce38144f445518aa2102431987730ee21c8470186a5076226622a8c22d04ca17540ec89ba876b071c353819b09f6067c28e84bf00fe12e434683b5223e3b54796905306fe47bc09291d6876b39342e1868d038e1a9c0cd84fb033e040c1ec85490a5614a428e84bf02d201fc1e484b90a8a3b5496a8f2d0b66015c1a2838106ae145428d812502b200a421b8551052e390493480f70976159c2ba8e050af215bc1da457996ca14e45b845758ade0ed42b8cb630a722dba2b7d0170e45159e2b38c790adb14e464e45679c0a327c29c8c7a8aa3073c21f451d860e071c353819b09f612e42a2851d0aa215a40bb84030d1a41cc28d88370b8620fc70292888aa3066c27d851d0aa23b5431f841a8aa30c1c0e386a7033613ec28e805f00ba16c42a8865d02ee3a622a8c4fb0d4e066c28e85c3016212e42a2869b1c9a18dc2fa84d30b06146c41f8e0510c214fc423451d80c2017c00c86a7038e0c1c25c852b02ee100c20d927b24363b548a1832d0c763f4a27ec177080513ee18381c70d4e066c0bb83fe89df1a9c25c8ed51f3e450a260c9591e5a010431c863b01ed12fe7fc8e28896b161c33f8654895f493c2b38f60894716d48be449d80c2433222dc6c908b512164da89ad135d120e0258efc89031a0c35444638efe1aa222ec3cb07a62e22023c19b008e0662229c299239504160829166889f07b4733444d84860f846bf44478aa216042548516888717946d583ae88833bbc8a183be884f0d347e48a00884b1a241238e651afe05048fc86690cba199c2898515208612d40e38457019643fc17c806f059e0a3213bd19b161109961328276881f2e1c57f83931505102613b826304b235f21e8c54f22090f3e01382b386020aca1d9c595039d0e2e0118011045d0df62e890ab21750c76520859c862b17ec1138a02820f041c1c542fd827a0d5489e42f18bf60cb432542ef8c0e3c22174d2c31e390b461a6812906d90b3e026804302c50b16014812124d90b0e1a6910a8583) (ReplayFast.packedGroup 6 0x3044718971072315341c840c196aa2d1c3ed8b45018225c400686870c1e17e42a684c9102a449c35484390c220fdc7a4849a8183030459d445b8cda0d3422d4815875e1824301851b169e25b45a8429d853a205447149e5801a195c32d854d026a416477c4815968e25c440a854d10d6236e2a088da90d7003482c8e751eee130c927429d96aa2cec4358b3b16a62d544308b4711c60e6c56a829d12e314e45a5429d801a1a1c40a854d0d52417c18383c907ee281414e848d0392492a471cb470a7e2d1243dc00d10663df453a839725d62bc20e8c1d115a921d67048007058240dc0ff86031f3521c627a8b8090d70e8452c41d983b2365a430cb4d0b9e2d4a42ec34b0885215670489f890870e8453a483fa55a48d241bc5fd013a0b9241ac6b325e618ca273c5cf09d2139c8408e0d22a120c657e85cf15fd207e5c285cf170d206e1d08a7c83b307643ae4811872e29d2403c3a114e51fce00692ea8fdf0034341861d0d520c1c8ae8f688fd32dec3f0c39b15e11f6e29f8b468fa70034929833111c51f3e0068f8102f63dd423a85f30776102471484cd0f97023c24b42a985523d7c0fa46a58d4a38f23d8c7b107763e023e2c4b90e4d1ec60e7858d1da91eb67ba92e70cca1d023d3c39b17111d0623a81cf25a214ca329cbf3187e30522f5c00d130e49d401445e58a9a19942f5852e89eb0e8453d443d874229e220fc00d1cf90ebe006854d1b261b1217ac6b90e8109ae271897084b3048410e422b83de492a10ec00d1c91074e006822118fe164c4d24067a35a195c33083df09024324297869b122617e403341d1872e2962091c5f5092d030e1f2900081832b541cd8b54817f441423140b189020f241d786530bc90186006812b0245017e07882f50681017602e8b8715b60e5c0938a5e80bb01740938ef680bb0d7c1d0840e80b7171481a40198b0e45443c487570ade13a48404017883e10f2006c7e9001a13d43d380bf002e016c143801910ba0da478e8e31205e05f433492bf1f6d006600685c3107e006451f851b00be13d43d3805b03a6044c0f8805c80bf1e9c4f290450d2e41ac33a886a80bb1e3c35987890f4e0c942e1805d0fde142c3f0405d8f4e0ccc2e183090f4e21d431a84bb0f42492c43d405b83a21f4a00cc22b106e20fc00685c30f4e4a4c00c87f31022438c946906b10360f2493f8860803320dc42e87b0801b017427a87a703a21f6c192805f00b60a440068019046621743e2405d80c20174030885d147e0962030c06110ba1eb2030c51b0f4e018402f80b10182074c0f890890afe3ddc2a283c90a9a030c93d921b10861e6410e81368187201c3f740c1906e146c030805f0a4e2904060928d24f6206c1e4921b0a8a030c10ec4f503a21e9c19987d281874a2409b879881834a4c87187f2816313d43d3805f00b6003400c927709ea074406180c101621f2c1cb87cf043a1a6c78b826b067901763d3805d00b64a02408c523106120362fa8f7c90173f142d147ff8806104a27ac4f50fd341dc41b44f59caa1e9a12cc7b1106d074e3d3805d00b607c40ae41d184aa017c02d81d304ea074454685de83a7095402f805b001a00640e98f7d210629bc13241d383a6095402f805b0ffe09641ca82651022420c533422b8a4a28fa0e9c4f50f4e07c41ce83a303a6217452a87a709ea07c41ce83a303a609545408f1c83a71e9c3f4821d0d36106c11585fb03a513d6406887109ea20dc40f839d0a721e9c405928d20d641bc1e4885510c120363d3805f00ba016c54f8527106a0e740b28a6b101a09cc131928d0822378254fc837073a41b41d1805f05861fba42ac5470a721e642e68854951b003400c8259146a08ba4f2c9e50d2d2a063d3800d00322a047be4a899f6e105a540c41b14df0b641174a6b80b6017c6c0805d1aee1e9c89b825f06f636144068411251908ae12a80c10162017c02d800d00320cf4115864504c929a62fc8f7c94cf087434d4259801a0064118421d80be017410e41d38f4e41ac06180c10bee189a0e8c25904c63742052c1d3014a074242ec7a700ba016c0f1885c947f1e9c02e805b03e20592160c09d05812176093815c9037018402f805d0dba3e323d3c81b10ba20fc1cd8a3f1016299c2a087a694cf017402d812702ba0794949485d947e39743d6c85d0f5920d641a851f106121762a088308f8b1f142a0885c94ab1e9c2a0880a947f28fc40d4a41a4fa207a51fd291107d096602d8dd104b2097c6bd4a358bf63df2519c58723d9280e1e48e169403161c2e2859a931b079c4c649eb8cd2261c15883c493d3013c90049e7918e0e5c459457987be47042bc49e58cea19dc40649df866227722e4c9bb183a172460a49dd83da106a2e0c6670cc619a490985c0935b177c2e045f18be20c0496940ad85fe02b249fc4c5099a203a0c1c967074a297a0c0c18103051a46755909c8bab2a041cb8afc831329ec1cb8af683031a440c481811b2109ee8748d7283b31c04163407980f207642ea8c1280f330942ea85d1137501d60fe804304f624fc03980b500ea1a2c057807900b616e44ee89ac81d73884075841a935b07f413d89ac93bb0d344d249d580fe2692188c0b90a0e0ffa185c30b062228fa4d0d1f11fc9260e4c189d517660e744d049d587360e644ea49d38cea48d24c1c9831642))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2a3c8c00d1dc11de60068f4883d300340f4472d801a3d1a36cc00d1dd119fe0068e288c8f00347884619801a3baa2aec00d1c9d0cbe0068778819700340654029801a00a20f0c00d0aba071400c86190bf2191c33f85390c9e303441c8a790db205dc8c685610dca0e8c32d86111f02032c4d98a3d03c21334049832f242119fe0e28a690c31191e2ae88e28c332f6c2aec00d0aba071432388068abb071400c8fff095f00342a686e51ec507160e28b7b095e2fa435f8bf31086482c00c44af838a00645bd8bf30a9a465c3f0426b8b2645fa0e2c26b0c9e09ac1a5800d038a154c1358685095e210429286c4895f00648cb85410736231a135c1c5148600620e4c805182907160e4864f039218640e48bdb11c643a400c81c50a72303460581770cea173c90c826b147a302404e823d033610e48e8912284d719fc7c089e909c611120e4c019095e09ac42a855d0a82242c48488e721f2153433a851f232e1a5c46387890f1e1e441cb86fb0d661cb4459905f0fea37e470081c9117521762a68f7490ab201c135c4af003209ac42a865b121d21567048ed1147909ae00c854d02ee243c869826b219d13d64bb8b84895f030400c853f17ba15343728177121e4b9c86786691c160c0438843af8a9a4afc5388532818315044814019818200641d784f4887b14f45f443af97e617e47be8a75074221ec5bd40c1803213d41d783910c9e00341d7801909ea17e4709923f0c1e030479984af08e213340f380931cc616fc0cf40c189ea00641d785f90d36180c43a8f7d07220304874852711c614e46048a1b14f20a6410c8d49057234ba1d7c4f5003217e47be877f075e14e421e8b7e8eff0034323c54d1b261b0227ac01909ea2f5c49b864712e113d6403801909ea191e5ed800d0a9a364c73a877f0d36191c26784c7249e3aca403c5410a7e23ea3bfc00d1b26153432d8f648d9f19b47cf46bf8a7a23f233fc5f508ea46c471e466f8422365a327c5410a722402312c53916fd186629c8bf687e7161c33f83f28abb150447f434b8a82239a14ec4f10a1506462c48299088504ce0068e7500d61b2a05fc00d018e4b347b4401981820a7435f801917e602fc099854d075d04ce5f983af001a413457f834b108241644f287db183a06442c384c31df204cc3308a1f257e3dd40b48dbd184102fe5f980bf075f14e460640bf97e602fc2a0890a817f00342a6884112da2e1c57f83cb017e287c2ae83af184115762a684750bca3dd429981cf0cc23efc35443af8b120a6442e40bf8a9a38247058657017d006600c8bf10c320ebc00c8bf10d7e0a74060855d001a413457e834b107a41644f287db183606442c384c31df204cc3308a1d257e3dd40b48dbd183d0ebe00c8bf1075e18662a6855c875f00645f886bf075e157629c8c0a875f00345c2883d07362bf434386a9060e0fdc24686cd021f150448440b189fa136460f85890add006635f829d0182173c08783af01621574874801910662f9c33a86970f1208d430c87f315e11866408866d20be3b4450b8bef0532489a00cc53910722fdc26d867500321fcc57a40198b9e1a5c3c480190ade301c2c486131811139e20c8309228d02c600680b10a3643a4435877f0d0a40448308ef90126375494b40b1a09a173c2738af10cee1a5c3c48721046a2044336905f1da2285c5f7829912b602c45f644e78b9e14e457a867700321a5c60387890c263024240c589047a13a42b743af821e0ebc2a0853912022dfc1cd8af51cba10f21d7cb7b17d20e6c578853d11fa3974421410f801a0a742e786bf0a9a364c08790590322130c8ae8ef90ee61dd4330866f0d0a08d43a98f750a5e1a5c23283c3144906460f8924a821f0a742e786bf0182043c5bd84810322146c1d786870fc112062a6866f0ce619d43548bed17ce0f2430984dd0c9e2fba0c8c6970f1e1acc8fe8a1720be210a087c10f0a36147c1d786870d0a47941cd8af2821f030435f829d0a82043c0068d930a9a19bc33986770cea1aa41e4830703220fdc24684810c3a184c7b4890720ba23fa240c00d120a2fec8308f688323153423188c715e613741e8410f8a8215342e786970f121e3c359810f09ce00640c886830902118c0dc88bb0c6106461cd8b82821f00346c9854d0d0e1aa418383f7091a492c087861d1ecd043e0068d930d0e1534354830707ee123492585cf0d2e1e243ab810f087208f48408905183218647b4410f9c7a18942369219092a064408744e79b2615342e78adb118e1fbc57c858709ce1b343be84bb06923804522866d10a91afe5ed880717e62fc414e85cf17ae27e42a686bf209a146c57886770d2e1e3c359893703d639d425d86ce900f2f6c40389f90d7e146c2a6904d1b260a74060883b0b9e150429f8aef11f619dc00c869717be1e3c35987ee8d7f153435f49f989ea25c64b88b7a8d7f0ebc35f866115b925c65eb8bf3126e210c5f98e5d0fc121ae28d90e90aea4402403c53f17c113d641d84f50a7e201c5bc483b8a7e2f8a27ac5410a7e23ec5bc839b1cba2bba14ecbeb053a13d44718beb107615342a0886b12051f6e00686830c3a3be227acc1517021f6c27a496d8d0e1aa41fa83f7091a1b32471c539180920560938fb88fb72e0460a8beb0a82240c1cd8e5d15ed0a765f5853f17b903065a38b4d053a) (q (ReplayFast.packedGroup 6 0x14e453c47a181621e84905810f17e11e8605883f300ba482c21e86d583e21e82327c4df13d118960f983310835145e40389ea895f19b478a8e5488a32bdc058839714f60d3c7d584a687e70064580845100320fcc240d20b0161017602e84af0736120402ec0b1039a01747c840b180aa02c2245c7f712150656606853917e5015602a8195087b122c2a0843c8917193c47e405580aa065428b848b072e0e74312885b12cd18961ce866d0c4a24dc2a08f0717ad189642d88888a2f0654245839b095f239c2a08b7a89170654240c8c70a822bc21f3c5f9102d0d4e2a4893083a313242c14195803201540e883e7072e0e748f581e312ce3d6c20d8417024e3eac1b78fb706a606521f3c01900aa07440ea81eb0d963ddc7ad8fb7038e06fc73a91270336011c245435386a239620e8c05500ba0734645866d1f560d4c0e8862500ba0734645866d1f560d4c0e881d587ce2bc20e8c1e5033e421478392e124721b542bf4189813a066a060c299149d015602a80b196aa2bfc00c8c2907a619f460a80c117e5015602a83cb03aa01540c4848109da01540e881d50a2e120425780b08def0c9472a41d580aa07541e5c81115e107560e880550dee0f2c276851703aa0f4c33890450a7e1e643c485450e423aa496f8169052e14c426c856f0b120e5c53984fd14fd13b61cb884683ab0e5c0ea81cc87971bdc02a8517003220c41e5851b0a3e4404579854909da07321e5c53915ea385c1e48f7707951bde02a81888a2f00644fa4451872e2a120eac51b0da242320e8c1d100ab006402a8c29182a2bfc5aa8bf30cfa0f4c060c1d50e4a0f4c33e8ea925be05a414b85390a7e30345f1918709fa300461084db0d4216242b7879c80ab114498080550182150487d445180aa006405884510ce21bdc28b8af107a6346c75492df02d20a5c49b8bd709fa2fbc82f82990fe9145e02a80b10dee0064228851f0a2e12be1e986711a36148c75481690a8212bc8c389008a2f146c880851715e51bde28d8b4722e2147c5a48517a30e152479180351e6210b428b44518a362fd4728851f0f4e27fc60140b18162114433890450f0e380c37b8af107a61a8237bca550901129e0608bea89031504463445180320fce5fa82018a822432058c8db168d01561f9805509de19c4447839b01620f4c0f18127033207260b48d1b1d5102c640f81c880ab0fcc33680190162146c22884051012290c02a8a4107a61e2c87481e3024e3eac26e819f03320dbc0b3866306a605a410080750f0a48e4754828908e21c9439c852f0f4a151437b44518fd202c428f848100320fcc3d383cb08a23aa40b484a707362cd2253c1270da5120628d9101094e2bca058c3f3003228fc52c8481184e2fc457e8a11208a14fc1e9878917c21e6439085451d524b7c0b48297016214c2240c66d090241143c487870e42380c5338a6b15e1299e82287871c061e24390853914ce29ae1e98ea91cae05a42a285310cd23eaa533ca1d15e912065808bf50cee14fc34b8be50f123b442408c2294b3006460b8af714ab0f4c70b4a3f80320f2c70b87a78f4e2c021f9c019168e2d4c1f98a3f16ae14e45a58e17143a0f2a4ffc54913fd015628d81e3024e0dbc02a81669487146c3684055824e12f402a8efe9483146c5c486d11ca128fe28d851f22e22d24253c1e5024e1524791819f094e160250ec1eb0f411b460f58d8d0da1202628d9101101207ac368c6d109d9223e4188af689df006460b84ef184d18961cd862516f51fde2a08bf2895f12bc47e445d8c2a185c06543cb87962b6c1e5845d16750f2e44783cb0fee2c020e2c3e5038a41322e6c5cd182127e614b81ce936f0cc418f80ca9227153482646db8d061b6a47fc7550ea2489a430c9df1439210e0e9908e8d7f240c29e8c04881f0c6419380ca87f302d471141cd8d7e103a0d2c3e507f2256a019c1a5006607323e9c5590d511b6e30e87d28d831b6c83e46bfa44a2b6c247c39714bd0946144825087e721845aa41e1851e021c14840bf8172031406381bf037202fc4fc848f033507162ac86c1249a241a033c4db07e500660f081c50032019c5f491e70d7d20ce2e985c7136d1b0619b890683c300640e281e123ce193a294c529122614ba257c90b0a3e23fa0f0c019038a019e2a68066838b07845bd8bf3108607143368f0717b600640e281e1106612bc2a686c0895f20cc5eb84af126d27ae49b8bd6801b00344f543b9801a0ee249fc00d127d275600689d4943b003492949a5801a26924c3c00d130d15e600685788d8b003436249a1801a2682219c00d0865213e006884e8c8300343204639801a18e2079c00d01e5192600686488da30034368463f801a18fa2d6c00d0b591b0600686c0940b00348704409801a1022162c00d058909c60068270820b003408249f9801a3da24acc00d12b127a60068b26884b003421249e5801a4ad2213c00d084d0bbe00682ee9367003494c406b801a01aa39ac00d0e6904fe006813e901f00344074977801a3be24b8c00d23b125b6006926892b70034927490f801a497a484c00d2561241e0068f6091f7003488748e3801a480a09dc00d027522ee0068acc8e530034394487b801a376243ac00d152921ae0068fa0891b00342464855801a2f52420c00d246120e6006911e900b003477147e1801a) (ReplayFast.packedGroup 6 0xe6c3f18bb6906319cc4f0476790621d9c61d49f591ce0e6c446494f929e150463941bf821a06fc4f7cfa506d527b68fb8a8a925b27b4582853f161904ae0958229044224b24f6c53b0a722c0a4f5cbc10a722e9a4f3c69522d504ae1b4836f025621aa496c86b00c20daa48ec3a115c12416482892d0a7e2472482c5410a8630da473d1bf0a824352462c8c50a822b7a464c279073611462288b0d0a7a232a45bc1df11cd10061a78e31116e100471c48b7869e38c47aa83be916b27dc4f64891911a224445a8397116d22d62a18397150d22462a0853f072e22d2446c88d1606150c465488d8a8214fc464488b911a15044454819912220644e347cd8f9a24124f0c6750cee2c7a434c86905c1277633886a093930e5c4be49c19866150c494446382e2153423149958a4a1b4248cc5410a7e2462448c5410a7222424a0c397073622c2428c5410a72250234ac53904ed179e2f388c488a31504428400981be0f2c34a800885e31974842400980120bc44e089dc85e30bc4004c0df00121142449c9c90a82224a004c0df00aa00244ca8a690a2d0f7630583dc932b037c02a8009132a277606f81cc932b26544e2c85b0879270606f83cb00aa0bc492c87a087f70fec7b681db0c1a100a4d4cb0f0a8223421eec3dd10ea07b441c4995932a174c4cdc3a314f526564b3839701be25f2126c1fd049924de19380710529248604a849689c30124026819e871f0e3c8e388b6828713840a1491598ca14ba487c9870a5d21367919191109920ce4198c3d0a7e31622bdc57f02ae15ea323c4170afa191c2c1488d937e150c446488b8a7e222a059c0c501660cf2486c3a3158d240e63785391929116e4d4845a910f150444348e78a9e15fa46fc13d03ba0572463c4cf098e3c6a1f6c13d07da0e1a43fc3e303051d3e1f1874e82bf047c0af41438d1a050a3fac3a10fe921a68e282e2908f27bc50542f19eb614142e180f385e203cc878481b899a131406547d38d0e0fdc3e944a78bf2415c46f40ef90362e0a06fc0df094e397407744a781be129a077c0ef10e1037e06f85c710d2211c72e8a7c90d3037c2e38bed0a822412423c0df01de171c1d08b82906714e429d8c2e9013392c7a745cd82d23e9a29bc9870a6d0e0e1d08aaa835f009c00a822e81df06bc077885b0b9903be0d780df0b860cdc19991eb1066149c8e6880907c24a7428285c3095a032c22780ef07060a4a419c5c3035e037c19b91eb06664a74226883310132024325483386661414487841a901317e448847678a7e315a31bc4dd0c6d173606f8337906617344da40df835e037c19b83e107c6182c3b3480782c205940928072866f037c0d78415066e0c8c28288072272032a403c60b035d1d9e282855d13ba032a3a7c1d7082d1bd629c853f13811926059920e8b9f27841d18ac488b7271429089c6830704f41c3412f87d60fb406540df830604bc1a6866d035e1a2c305845b0b9e037c124850509c619222e7c5050b86486c2c885ce8de717e446f462f8cda421437a45cf8b1e19222dcc4970a5e023c4c344838926120c24b44ef97f2147c5f54183825e19b41a6910b0b72414a097c12f09de0e840c14509917604940ae44ef90d2266a097c1af09de04ba27fc6650a12486a277c2470d1614142e1814113ca35fc2e7903f00de18243068291096f2b2c026815c825f06bc30485cf025e13bc306860b096e170c12386010a0a1bcc317854f09fe19fa317c52f0a620ce48ba45cf8b860ccc37f8505096e4a7403883e10a8d04be2e7812f09de29d22e7d20d025f06bc28285c3096e04bc1f183e106661bfc03885478c16032a097c1af0c1213bc12385c30a8e0e845bf8b7d025e2e222a3ca79150a04bc53b44b7848e1a2c28285c30c5e0e1c25b813d0c1a032c27fca0500e21bfa277c2470d160d6428285c309dd0e3e2a091a686b7071c06541af826e01e41ad81af0032091c34685050b86113488589e51afe0e3c03783e3100e116492280ca86b701e40d7835b0b9e091c1618994835f04dc03c81af06b6091c34583590a0a170c42384ef8cda0d341688959101106be27787a9035e13fc0bf82470d16170c1ac88c70032240a27fc4ff06b643ec47381ae89ff0d6c27f8e5d09de211a27fd0f906b513be43f835a835f04dc1ad85cf00f213bc2e18c0b17fe091c5f8812f89b6151c290868b09fe199c0d7838d079204bc3b344ff8ce2486c22584ff0e9e41fa1a9c68d0a4a05041a946c58aa61b12426c5491099240e48186f30509240e71684b3143123f64ac921a918f0f8418f8ed8917b0f8417d841286b722f4481854126010d661ac835a917b04dc03c88c7117a239e7bb83e30d960be428283310196091c2e186f311b7152c29781351cea11dc23c9198918f397443848bd90863012447c4b90e69210e29c8bea906314ec29c8c2c903f1a1c1f78842902f248445e481189c63dca404d21b0d9248ea403c5050b86091c37f831f0662185440383e30195201e28285c305260e1c198813d01950b4611482d08fef0cbc1b447a18f422b6c1ce899a8f430e6c1d2897c89db132416081b3122a41f21e5c3cb111e114405884ed0b9e482c08793008bab3e441a78369044208a433683f3820a04844f443cb8f4217543d083f313ce15041e543f38f420fcc02e8a1d03aa0e5c3faca750f4b))) (q (q (ReplayFast.packedGroup 6 0x38e33986751759030679990b708e205d4014403580322a12015c02b01c62bea015c2c901c607340158525006a2c3c29f85410a923c8c58388d115d207940938489033d00d616481cd0056149433b80e3001205b444688c50ff23c8c23281bd006a03042a088d311360c3c7cc84eb0e65030607182c9039a00ac0b688c5074a149433b8035037a19c44468f2308e2401c4c08259018100d64468f2308e2401c2a485250fee00d20decb190a82235a0b6c8f70a4a19dc40a8a350a923c8c26e919122b61882015c0e3005605b44d440c181c627ec58c80c115ad05b60de800901c607340158019118a22343368f0702da1504465889b11a6235c224c30f0e6505b607181cd005619b44468f07037a00240b68019118a0e945858b1513f62c644c0830f022a47f43998b110ee6172c27b8448837b038c0e6802b0b9106663598e008057038c16481cd0cda00240f28127033e066458e8b0f143219d429f90710d2e2c1c3c381bd1c062ccc01586a0837b3a3c9254199839a0b24004816d03ca049c6458199042206f444f92348cef0edc283887c8adf27ec29c89fc8593038c88089e701c600242288a431916084491a8673059214e45718b25074a04544c242c981c62b7c1d282c8877b0e944c242c981c6260408a91e282db19d44c181151061038e1cd80e3178623c45d0816d0a8223d20b6c0e30cee0ef416487e3174220ac0048a3d03ca049c5a1819f033229a40b48bcd02da2ebc26d851f0d2e1e243c787210ade1acc754858717a21fbc5e548f181c626fa3f1c0e3172614fc5d043bd87360ef22f1c07d015e02ec1a082e2877b038c1de839b01c60b2425e89a685930b24071c39b01c51446040807d05c9038e07185110fc6178c1e547e384f224240e680e3024e1f8c0f288f08fc707346458211001219dc59a92350fc524260e6905f0a21219679289ee8cdf10e433745e38a4a1fe22a8c5250bc5144607185510a2221944fa88f783ca049c478c19f02db1494791854902da2ba2288c39b0a2121961cd8864822317ec040807d02220b8a432c5110aa2038c00488e703ca12f493281270cee21941ce88f719163e444c882112429144628888ef8a7e2dea2a8c39b165a0e6c2a848e991d22e2c29d8b9a91d314e429f8b8c8aa323bc52788e90cee00242a8923491df09dc29d8a6081c70e6c071481583ca2052458ca770a3e29d22c5c53f144514864f8853913e5138649e8a970a422a62230ca5b0a722972071c0e308c2123e47885411739118624780e30cee00245bd84610f12242434b44618892136c47644498b121d5c3be8d97068a112216ec53d1161038e2c581e5091e049c1b58c8b1ffe067c0cc84e10cd2199c43581bd02ba038c3c288ef01460454238813508c210dc16e8f7c91331534893466f84221b022c5c677001237ec1ce858b0d2e1e243ab88990cdd162e0048b9b175209dc4d184db024e0dac1b78115068a08445dc8bb70b164262337c53922d62e74337836e9133049c1cb853914c5017e160805f106d1fbe2a687ee8d8b41f443d81b28d831b0416045c9a0be223212cc34f04b10ede34286c4834b0f7c0d24337866e17221c0c4c91f7500c60188898815b0edc056410987020422162c2c5046118e634689e4884f19b421340dd89ba18e203bc0dd00ed04fe8e0813e94173ea450f4971a38225c24dfcbbb07f714e45d04115822a417c1fd4947848a0c6414643fb822a12f41fd88618dee24421fdc1151ed612f44fa43dd86320a3a08ac1150bae0f741fd8e5b06663db40aa86fe87f70f7408a860915190f7608a88610f8247341ee91cd0c120fea430c11500aa141c1a7825910c2183420048618b1e005401389be822b04541e5868b069a091c72e8389071a21843d18e5b07c205344948a0b1d7521861e58019151915962b288608867319c2a08946822b002400c83cb0d160d341238389071a0f2472e910b151a3c7408a8221150210cc54f90230f312a7e10889d2950300245408a8a951b0d34345824707120e340e18a8d1c623e1c7618a9582960a32546c68b048e0d341c48a8d062302ec1884a8d84420d34345824707120e340e1835905a219b44ac89d520724c524e9c0091846305c4e98c029517300c28f8bf4950f13744f44a818daa43a2538c589088529be9158c9a94d731ac29c8c9281830f340604a67919a29661c2821c94ab135424a4a53869a091c8854a4f971e14ec5db4a43961e14e459145d58a0e1752520c34f0cda3bf494f82291f2528fe6f687971bcd271e1e68e1691db23b45cc49bf869e141c33689be9213147c476c54111d90ef647a854117410876435821c84830e74484420f8482083a0b9c1730a720ef24dfc68313491bd637a89c70a7626fa50ecab70a722a72484d17914a50876484802304392186342886086870b5c1a1425984b23e424e0c1f1205e24e678281c302c923361148fe6841f0a9410748cb9196147c4664925924a14e42a08938924b316429e8924867f0cfc2a090de914727044518926938315042a18c30923324644e0493d8a46147c5534929927a24a429e8c5c927b14e42a0893c94332c3c28f8b1c9423059c0808164941712b43134315812e0c5229bc1790a6d27fe0bc89f70a6619a46d049f782f214d24f0c013043e49ca3fbc34f0fee3e422e0c65d0b81006e00d82928fc7) (ReplayFast.packedGroup 6 0x16e02d8a691221016e101805b009a03e67c880b080b71f0402d89111f2203e41b5405b84061f040fe805b1222092c197810c8497093c2ee824b01b309d406c4253939e14e44ec424b8002092c83088ea849706bc74685fd0fd6444a101c7c1122238c41b78369025203e61c2886a80b71f040fe891101f20004342820306d208441e58c29184a307402d8c1481f324443e081fd04060da41b5804d0bb208740008221020a499c336929f029a160407c82670495080e1a78a6683fb244453480010d12094c139826d06d60134131820303fa26b2136c25304d909ce1b4826d8bbe1702129c0011222094c110822904c60dac43580010baa0e12131c66d06ce0fca129c0010baa0dbc0948a58849711c424a422594a600020a6c14d0a31081e1b4812910d508163ad8626829b053428741db844217642c0405180a212720d5c0c9016e0cf20c7ce5f0c9e00a206cc3cb137500060c780d900020dbc7108e88831f049c00040bf838e02fa0abc09309a90526049845c81b300040f1812701b104c64ad9262821b0f2c4dd8a1f182a30941be8c1c81e703cc7ad410988ee032a07cce8d1d5902ae0418473043900c625684d280030004406851680030004018807381f2388407584eb083610540388e5b1f22076c3e08307120e100a018c0311e3a01b671880b080630004018806d0156216c7b683330442055c87481090b0204340394109a39a0ccc14983031eda076c4ef87c10a8d01b606c81db03e2149c03640d98212105a055c0310002013405581f102ae052487480f3026210547f8838701b21142098c001006202ac0ab81f1029201341af80f31c6e104487484051de209d4418810d801206ea079d01301e502ae000841b0c763df2018c001015600c407cc36f008205547b6877281db0da41a88556815702ac4e280008157000433680f91e3a0da41b786690cc604a40558e5508361054874852703da081c05680ed0e76027c6cc88810a7a257a036ce5b00d903e60558e550a4e43a420a80f901da440a07cc1fd0b6a454a076c0ed04be098c6c240ed9b0209cc6f040d981b20dec1bb8db681b336d46f240ab800219147be40a981d61f8a053ca25184101ce11288cd04aa10141af83711cb60e9c38d86bb0fee027c7378e8d089e4b1c149406da4c2058a000c48b000201b405383691e3a0dbc1a8812902aa3a0403981150152104c2d8828e8153029c1b781291e3a38c40aa8e8100e609540ac814b001210141af827f064a0c7c8da883121d240bc0768e830805029e004840506be010c71080751caa43a42938de71bde097c075822501521f0410e8025014e104c6f8815506ee3e4415c8a3e814f379c71b80a7147e0dec6dc40a980ea10141af83711cb628fc0a58e37070d00c614480ea8003122c00083691e3a0d440368031022a0a54148831f04a500c61af848b0012000478e8e3106de0da41a8806d006210140f88157031e05248748dc11b72362c6ef81ab04da02a46f787050d5637b41028de68153104475c8df101f2379a018c36f02520da41a88f1d001210140558eb901520994018843f026212148178dc91b4a36240868efb1b7d02ae72a84130a4e24e2054c36906a23c74004866d1d7200c48178f7d20be3c9c7e39058806343a42938d8b1b9e377c6f38939006237c435a8e850e5501b6426848a807319b4283834f134900062458009080a0d7c426803903b607b40f890e90a4e000412a811504520884112809f0fee1aec38d83a706e21f0410e8025028e36e41bd83791bce16c46f8400183e2149c8748d8b03b610141af806d1bde09cc000838b0152051c1678db91de2429c40a40a9880a0d7c1b882e9258a429c51f40019bde0364139840506be0af411180010152379c17583130e0e1ae438c8f03074e36cc1bd81491b7102a6182824a80030364139840506be0dc472d83a702921c6438e8db90e0e0004054831280db07c429390e91b1607b40ed8405082202ac7ac8df11bda21946e085b3067a0bdc6f3826307ad00e601c848b022a0f2c3d18620807321f401c8e55205e0be4257833d01ea3aea01cc87d02ce0134508816509162134004840506be43a46c58039214e3bc46f68de704c61e5c1b88377014e37c201cc48b001221348748d8b02ca10141af82230072104c6f7893904e60dc496383d907c20aec51f4039857a122c004884d21d2362c7468da7007210fc23f806c807343a46d38d8b0e8a37cc35b86c300721ba46fa847f09a121f624582110012146c293902f0792006470b89d2909b176408a85de906336e440acde706f628fa3fcc9cf0a82225a3fbcd8b019e369a3f7c83b17e51d1687485271b4e1d146c544a9895223aa3f1c36f008205543b9ce8100e51b6e24a89108cef40f46cb45b385b23df2084c36b021205722c0c2930b6210522abc5b308290146027805106dd03b672a902f05f207c43d183e913823884076836f025201cc3e086db010e155c79c85808b970a6451745c98a82252227bc0c91d3513ae0aa900c89bb25442a08c748967453c5f8447d8a3e146c29f884d17b107a661588a4808f05dc3cf892b130e07a402343af8fa60f0c2a69255096611f41d7802502f91226461854115490f0e1f788a0859323e42a08ba684571d5c11a9051240e0f0a0e6c7d30c3a187c246822b019505b61aa838510a9)) (q (ReplayFast.packedGroup 6 0x3ebc63742398de21a5c3c38e030f1e1acc11c8933091e11c4297854504d6252c8a0894284731a5c3c3874b0f121d5c2ce8e47246a168c2c287cd087211c429784371da215142258c6d250e3222095ce310a0e0d34336881e802f028c1a680010256005c12391572076045418890430386117200bc0010256028c06f837104aa0d7c13386f10d2e1e1c7018017021e31ec6378ba315722d8200bc6f10d2e1e3c3598017091e08e4135c54123fa28a211cc94b138e238200bc6f10d2e1e1c701878f0d661d7c3c48757047215042a1826b04e60e9c4768b9f0e2e13e42c390810e6200f400b8f2084d709cc16442398de21a5c3c38e030f1e1acc3af878904d609d44e383a711da23cc140871509f2161c1ea8e85047216aa13ac2350eae253c1648905115a42047008453087212ec71e895284d709ac8fe8274855f2144422412b8256184c08a427f8a4a0eda095c0a305a204ac0a3c14703dd04ae05180df02561afc492893b0ce620fa095c0a305a2037c48886bf124a46dc3c4875702564202139d1fd04e6281a13acb3d0a822362139ca2b157228c2135c89d0a82281a133c0011f160b0c12191af22ea3e9a10ec4bb045507be45087d30a9a0fd47a5925483c3199491f41bf85a20d34336826b202208720a3c687069a19b43e9854d1b26179492a89a500d20884911412b88720782051c057028e000401581bf0a9a364c4bd812b004e00542f5401b9f56028c0938c8b03ca07bc466801a837f051c00080570056099c4fa4147800200ac0df8273028e24b41cd88e8828f1ee40a3427380022322136c84902d237fa133c54d0bca21743a088ce84c714e45b64251967e14e459e41bf8a0e06fc0aa812a837f19b40df424f88ea416c06e4169852e05a427e424b818a0ad44114245a0c211d42f7420f8b22083a112c3d10195081e61c853f18a5016e2ca805a84072dcc14c8a3a83c341040da8e3c814719a433181e08037067c1a180a32472006a0f7c1271916079412841e1a47e3c8c2a4812b085a45520aac17709c611ec29a40578902015a0a6cc750b962d8a00dc0b50035051e09580518b260f3c0284123816a02dc314405b8c42107c05d805a81f348e491b4057800219b40aa8507069e496412c81e1029a015c2178ed1080202d406281ef0a5d015e0a681550a0e0964012834f000203e47918123028e138c2978057028a07be3ca83b9077d051603881ef02c9015e0f080f9029a0554283825900020d3c271852f1f224964466866d0ae63b4420080b5013e12545208203048a0bec02b921e824700040aa81e124b219b4062814481f305340aa850704b2009c1a788cd01f2048c271852f097215a2091cda10a6d03e60aa8507119a3e4412c834f03c2496400080f90cbe048c0ac8071044a41844078207005606ea103c2af00a1048e00088cd02aa4964283825903c203e47c88027020a0534103852f0a1a05941fc83730aee048c20042259b4245da103c14d02aa141c12c8001119a49640f080f91f22009c08285030a5d05360f081550a0e11c412c40f98a0e3e440138105069e19b4215814d0cd6164c20080b50d36027c2fc8e2501f1080e292868e82ab055482f81e082ab07840aa88cd000200ac0fe4155919a02ac80d8155043a08842c981da83fb0e14377821c815308744c380a883c300044fa891a82ab0dbc1b481290cd2198c333815483b70acc78c41bf9da224420aac66d015617d42f841459da21002054c025015104262e48c6881db218c28f886c81d70e143c58028815311ec14240739266018e48c87cd10de241202dc5931c5e18a2028c4731e31010631b81090e51000602d80a90082016c00080511caa14940f886f71c423ef4145831f06de0da40a587c12556111c2aa81e08083016c0208f1d09d6396a020c0510082016c0f1900d19150146039805a8083016c02080a900b60c9481889728083016c02080eb00b6010403a8e2100861f0435780010512018c1b586690cc621ac39c80ed1c3201447ce86da81db106c0a7815b0a29018e02d84eb0083016c1b7804102aa1dcc02d836f02aa106c3e080ed06d2016c1b7804110d60004031873902b2052c95585651f6903b602d836f02aa108a02dc0ed1cba016a086c7d50a7e1f5a07cc4df20ca19ac24a85930bfd03b6240805b80b639543e080ed0822016c00085250c8d03b6817805a80db2a2420d405b8002016c78e82e900da3dac11180f9202603cc07685da81f3016c78e806d044624442fe8f6b00020ba48048f8901db0d343368761058901b6000805b1e3a24440368f8914d201b402d80010d1a0d341748e5b1e3a244433682211dfa20347c583d9037e03b403e8083015e02f452a40ed9342041421a853481b317d4804841e80db2444534805b069a0ba478e80010cda0894778822f0bbe40ec27f86e280b72444534810d00b603b42ee806d049e0362076c1db01d9016e3e080f90002016c08681fd009a051422b832f0bbe3bc406c41fd8002115c10341458cda051402683670442063c2d785bb0525051614a85b70519043607c891100b612a4101810d1f3a0514746804d03f9080e007807d010607f63c18494828b3e7471883690cd24292086c05b12220004336868908b2115c475810d040e3a34026836703fa3bf40a241fd86ce0134336838b150d043600085d50161) (ReplayFast.packedGroup 6 0x29f21c5c3250bee46aa0aec15d1ca908860f8852505024aec0a1806f0259019e11083a3072e019a110d0db0a7e08844b4438387920c2476c41e983d214fc42c435180e20cc414a426189720d420c9c193112101060108040841f087c1074143804a050a001c26100050df60068f88858b1644162437b801e14221bcc0af0b710dde264893e82673634099436f8f9e0db63d887ac80071284001436b904e26aa0d0c5df034108966c688db04490d9e547843b15390d4632587c10ab90d3e80f834f06a214bc32d8e4c86a311e419c434f8aba21d420a4343968e147c5a4432f90f6243a187c8e9074227b2186c3f5048635fa185c00f1176491a181c8a124960fd479b42f79bf60e8427042e985d20e943d742e98fda0e8c3e840e38cea19cc1c180e285a3239c1d0833e82cf35fc38f909482cb078c022415d83e2050414085251d7e0592022c167008a057213ac2750de90b3e33a886c8593222c1d1833e858b0d5c36b418f831e00a433484570a3103e60ac80f885730f648af4285a5420a32140c1f10a4a05040b04275874627b2139c51b21d209ae0f192ba84cf25bc29c896a84b32a4429f8aa084831e4c52442038482080a125d02b23ba25ba114c22907462722114c967073a2912110c39d148d080e4c5839712e907ce0f982ee83fb2a8429c8aba819f1dac06741c3a3ca0e84458403793a2267c01b86a08377006400689d10a3e275a0c9c00113e905464af853912b9027e04f899c825f0544893412b930e109a04fc30b17a60c2c04f411b801a046a083c8ff1b2d040630d8640815714ec29c8a20813f0c345094067930214fc4bf4057877a2b8a01cc53d13450036000800d00ce141c1a78039048e40ec72d8f1d25da040411082290406109a01cc057001a1a0c033850704b22334013858f0071019e00680010032015c1a6868b048e40ec1c481c32629006e2468496801b09cc033800d1e3a08847b5834f003619b404f8ed10b79027e033800d013e041c310409f80ce00340838f6b1e3a08a4283801b0bea09640558593013d041e78e82291ed60d3c34383ef225e041c095400d80ce0d3c7d5800d0376015c0338507003609642a6881080cf07f4125801b03fa019c7d588cd06a20302033c1fd00ce092a08ac98708e214d42978ad10326475424b406783fa12f40fe8e5d03fa049c006801b03fa29a4133800106d60dbc1a2821104ea09ac08a856d0a72325c0338c80822b2f1c08a8dab025d09ae5b18c7104d62e9213ac66308c61b4a133c80d003507f6006801b04ce08a40fe427394d2006a135ca2f18d231e463a830f0b8a0762133c36f0252006c00681fc814745d4565819a8037028c25e801b001a47d200dc0a31cba006c051424b9cba015a101c98706223192097cca5194604bc8e541bf8fa6183c50280cb099e03da097c203194904565988ca516e6421c51d40a3801a246a01fc56322090036000800d1ed63dbc015400d801a00fc3008114807f00343368f07007d01ce34b87890eae48d47d78c18807f028c72e80a3001a06fc01f8073069a38c4110824b1f22141c336891104ce190c26784c7025e032c317838702964be2133c57b0a961102091c00f0245078619a88dc83a71f4c48341bf801a29a405181bf00e607841358221000219b47c582c30282090c03a8acb02ba20240e941bf8146397400080a301be01cc135821103c2244437881bf09de47945458a251b2e1d5423e8e03224a2d1a0dfc0a300e609ac0068229044206fc2328e5b214a1f0c4c341e1814639740518073075e24420e9c68d069a000433682d11f16050418891af1342041401484310a3106fe4518933122e1f32091c021088a4902085d175235e14c2076c1e10f6502a6014847b081101ce367800d814600340008115048e1a2c336858d02160d341c4903b03860b44309831103a60d341c480011f0e38c476181be801b003428d80a3069a19b416880ed0a0e38c412c8221130e01cc34686c925c501ce05480a301da38c411082d11cba141c4c3821104b2048c00680df000201cc238852f09de2894545854521d6365a09ccbf10a3e2ffa076c0a31cba048c006800104ce09ac1088139003a020c18880ed04e60a14632823709de3eb441e4139815209ac11082110246028c13386f11cba0b44006898702720a142328a2509de037c33b41398422146c06f81210272058c2778a25151601d41c383c92429048e0518687001a146c16882750256048a13ac34d024209d41b6412381463974054800d0a3607bc2ba90e8813f17bc09184ad013e125a054c0a90a0e09642c98e31044208a400c898708f60a042fa82391ee90a0600080a31cba02a47188019042201ce49987cd11ce246403984072549051e5da851f174d02a6051814704d60884054807f0102020c05d80bd0c7a17a478740a985a2397405441478146051c006427582720d6403a816284e7215c28f8866837f2a541c6414785a239740a381bf21d109ae78e80a2801b028c72e800c81834044060410f846e005e2c385aa801b028c1a6866d05a2005c2838e311f2209641108121021e1a2c8c9811512b227540064239897217ba087c0a305a2005c2838e310442261c0008f91024204ac108825901be0d34336810f0d1a0d4c0e989250d7e24ec3399234821f19b437886970f121d5c11c8433021e)))) (q (q (q (ReplayFast.packedGroup 6 0x11b432d848287170ffc632820286db185c30a82dc821703141f6813d070e1b74085430b942a44620c1c2470306187430f82dd891a032c207809501ed0a6e123868b06b20034038806f08ba04b4185414f801a17642fd819b02460b741a0812f825e09f412184150bf60ca47b8838b05ce0a6c04d8747088a10a4101412f882a3dc41c5812f0cae4212097c14f06aa42fc1c6867f025e44320a7c32906da4c54146838702a6053c0e8438b818a031c315436d86b213242fd800d051242d442788df262a0e2432e87811d3a125a1a0c00d03d50c2e09e816103720e1a16ec77f03d50a9e037885483070fdc0c14241977a14e45d1421d81c60bdc34b87890f1e1d5c359821d143a09047d790810a72084421c86c1157508763c487570f0e0e8410e853917722ea42c38faf09b60d84356421d8f1e1acc3c48757173e08745d1424195422a7410ecfaf0cde4202101d23f026a032a0f5c27907420e3a0cdc00d05a1056e0408876824f1b340f28daf0bea1a6c027865d0126049a0aac4450b7e48b2033c07f004202ec05e80672481049e6d082ee809f17d424b849b009e067a08dc23303fe1e6a081c4750bea1a9206ac15500a1019e185844480bb387402e405f813a17d402f883705823ee40cd82a3054e44fc0818341092e418c24d403982b2056c7dc40318bea384c7c140098002002200dc00d024e078c64581f31f720352004c0390036171c2e983cb00120e5c8f5897c803700e400d811b03d61b2c7ad83250406019c01886d50715046e08d89ed017e046e00d803903c600c4120809d03360c9416e90c48063078c04e819b00fe40041f48e0b08360d3c4b6401b803600e408d80312466019a018c0390236006c7bb8d8d00ce1894018867f1ce9046e00d89ed017f0e5c496406d8d42135c10e879c803700e41ce81eb1eee1b441e4851b0036046c893839124fe0e2a00dc39d0072006c1b68a3c80370e7400d80390d963ddc0f5806d017e0eba1cec03903c60e721efd0450f1e1acc3af87890eae19c42c38faf210246748a685ab0b521cac74a8770877b41143c786b31c2e0f2427343af9f6e384c0e39104875717d423784ad09250e761e58f6d04810dbe3ab8a6f0a72365c51882191549092e31b9061136d09061258539048109162fa8244869f158492b42fb8bfa4054705809d03360d3c17d8418869f1a9c7ba416f87be05bc1f8888f2359015e81b805705810cce1928e8885f73b1435481c105f6186425f406ba48601ac8a281b285bb3abc81b42618bf2390a0f9c1252459077e0db845c837b116c1d184e0836f024c0cf85bf2081064e23a92e702ee27fc3e2413188ea05c4299401b8072006c2a68130803736342fa8ed10cae064c2ac8101016a024c2658e632442006c027c04f08e61112098cd8d03d639d482c87db098604c20c9cd8d1cea416426189768253071c1838402823707ac8938d8d06663acc33f8093076903c6013916c80bb104447140339a3a358c66680331a0d015e0ff8f9a80ab07cc622403980720172004c3af001100e61e580550072002428285c304c2064a01cc057007200643d340e1836e415202bc0010326015402b92ef0af246e407886630cae43044b288051e0e038202bc057072e00e424440e18ac214a202bc451007201540f891b9037900e60c9803901c2015c01588130a0e38c47c8811b025207d41d9822e80af0384006916b0d2a0384006916b005600e40c98f9720360ef40fa851f208a1e242a0894100ae22d2070c0390756077c1a7836f0002038212fc25f1f590386202820304821b54125852301c20b7453f40e1a08a1e3c3598789046a19c491a8733244e18c413480e085bb0e5c16e424184820e5c86d436f832600e40ef834f06da0dbc1ce881886df064c01c81df069e11441b6c5f503e21a6c20b865b06d90d3e0c985f914d21a6c87b83f90a72092a16ec98914fd08a645f85411541077e0c980390d3a0f2c00685f91eda4734199869b03720f6c32d865d0f82206c1b7864b0bae11047b884b9069d00e601c83ca80af1d5c2a088af053a3d0201cc19303be00e402b905f1025015e0ef802b0326003401c841513cd00e60ef802b032608a4006888505ba015c1ce839b0071015e0c981df005608a400682dd110a14f402b42dd8c021002114c1df0056064c1c282a904ee08a41cb839b05b908a629e85e683bf064c53481df07f2092c114824b0a7a45ec45743f9899207c475d857f0a36102a0efc1df0d3a109c7a883f909ee450a213c19303be29a4213842b03be1144213c333032617e434e84c907ce175c7b888dd08da450c8e64229873a0e5c29e888283bf064c0ef8a690451077e0c9869d0666077c534842708570e5c1c7442783261a74199845103bf1f0426488b703be181c3ff44238e6e09b220acdaf08111046158897084c317d476884750cb627fc7ba860710360982204c5fd08ea3b4432d852f0a6a070430382ef10362482154c4c90bf211d435241f588ea07d4154866506dd100623a85db0de507ce29f8c7283bf077c0f943f98bae03ca1fac23f22150fce3e9810087df239c1ebc3a511150f56412851f10410f465c18a5f0d32211a1dec3bd072e24721deca650736292a1dbc5870e7a1d648ac8fae8717263c1d1897885bf0c941c58295051e105479d82df1bfa0f6487743af8c02) (ReplayFast.packedGroup 6 0x9d42fe8837036614447fa887f08da25b205bc055058209d2056ce89007101d648689e280ab002c01c80f301be095419292f1253a034c02a868b048e1ea478086ff25420d64108822700e20f8403a87390c7238bc10240758b4a0af48748527015a379c15d8ded02d648d43388675190614e462a4055801600e4192929d25e203cc06f80f701b201d40ad829500aa39a408e4055896610fc12c84c100aa37cc1b181591b6101d607984b325e2037c10880550bfa40244818211089a0c9494e80df0b0e41543c4878f0eae1d7c2cf8439021e0504346807100ea032c1ac86dd24f202dc235916e821f19cc06f810f052504762268141089e047202ac4b300aa130440540d9807203dc226800b064a4a74079813b0bfa402406c8937023b418406540d9827600e407b844d00160c9406980f325e24a7406f8211044e0474070892503c6462c81b8fb907b20aec08f80d9048904ee01c80f7001604ec19982de8277037c9788055064a4a74108811d0d2e1e243ab8e471065047622681410a36050c227811d00ea058c13990b4823b050488586dd25564b8c88d8455023903de005803901ee17f406f90e90a4e028a07bc32521d2037c29392f101e6134428b81e323163b541e48df71c2e303a069c23f043e0a3a01cc03921ad01ce03880cb027a0bc481d403980721a2c1238359001601cc39c8d7f23f20c1c05b80b900320ffa05bc84f050501ce01c868b048e0d640058073016e07947ff815303e6256490d8e2d0f063cba05bc0730072091c34580b680e7002c06f814f0a4e09ec704403980720d4c86b803901a617ec00580df0652192c26780f71ffe070c03981d3046e087207bc0390016034c19483e705a103be0f280cf1ffe0fcc18140d783ca3d3418140d3a1ae038c00580df0386006418587890f1e1d5c3af86b301a6084400bc4f501de005c06b914681a713d472380ee819f132c04a832701ed028e6b9869a807300e485e4025a06e009412182ff1afd009619482c1043e0c5434680a305fa04ec40d80250d89028e2b3809d0146034c7bf408d81ba010447d403984aa07ac00582bd01be023423f809d1e2638246b98ceb0072033c66640d38cba3822046c08d01a6159c3c540d3811a07ac78981410d1a002c06f801900aa1a5c3c4875704fa084449b80d301ba1ca4825804123e50a0e88582a70521087652880ef0ce228cc82240d384860f72046d0bd01c6002c06f82f703d60874194814f05820844046923514fe0e841fd9106811b0ca481b809d08fe05fc17b8255057a180c24882a30146149c6f78da71be2034c20382ed06263a44046427d8b463ebc13e83670a7e452a10ec1eb01be0874187427d97222a3a09ac0cb12da4a9a005c135146a002a0ddc18f120a19c491a88a2831f0f5c8f2416d97420e944e541478032051c1d281ba801705b4005818f1caa0cb42ef418f8016435a0c1c53f06d505b60c181350f86060c0c7816c836319c433a8bb5074a275a0c7ce5b069a0da4111866d0d16013409089591349060e0058135030605b485e832d1eb643c494e83e103da151a0c1d01305d105b600585da826b002c2ef411590320e8c1c7409b803e003c1184045827a4c52005c0450136045419485fb0a4a05040a2816d026a145c1708e0b221a002c1dc416d8a4a07947bc92bb0506442a09ac5fb04fa3de4885411581361bdc2ec809b008a042e123868d0a4a05046bf91f91c0e144c00585531096109204dc0450216026c87883e307c2404c4ef80cb20c203ae4ef91eb0bf60c944f081348137042c02285d90f52091c97883250d1a05046bf910b06b249e432e8357022a17f4804815f22d20b0404d80ea82bf1764113884f031e19fc1c281e7012a0ed208ac3251d12145a033c44f00ce1452085c0450216175c00685671e262944077858701be41143c7875f0ce206c406f8a031afd042e0228141021617f42ec82471ef240ea033c45901950156338867300a90116022816d0bfa02741428067064a4bc436581e322d2048c2938fb903e6087c0af806b822a00a2033c16d008a00340e1828900ce0ca4276406782da01142fe8067001a070c14481e503063ee408f811303e60a1404e80df0bb2091c185819b0f120db43ab870d050e0b044a3806a850f0034108821f050e365c362903714fe12341d0836505422d0a0c1c89903061762144c285013a11fc12a82bd0a4e382467380cf19910a1614582890581066e06283ed027a028c1c3416d808a0ccc0a9c00d029f053c1d088ef16f1053e539853f14e901ce2fd8f791d8a079400681110652037c0a7807304220a34170838d0712054c17f88c70b0501ce0e180e300e5053e2fd8ec50c063e7c32e838d071204f498a81771ef5042e006830e815b1d6c22e404582164bc419286f7029e17f40b6868b048e1ea41ac8123008a02b410f822701d502b619282470bfa0a341708285015a1ac481d40458a4e091c3458359253a003414d845d051a07b485a804482db17f4192929d0dee4bc406f85d90de2404c4ef82ef21d21a5c3c787631275053e430810a826b0c9494e91cf0bf6473480989df10d20f84065860522bd042e0a7868b048e0d0405bc19b0bfa048c0c180b702160e141f5876882170c64123868b06b2213c146806f02da0c1c75a40b7821617f409182dd091a02dc1c58355026a)) (q (ReplayFast.packedGroup 6 0x1d5c00b81e300160e8c0a88f41010a142c830863709e220e41de89cc814700e400b80c3007a0e8c04bcd9d13b500e600b803900eb3ddc1f1804080e30864166831d0dfa193487340419caa0c7c31280cb0a9604ca01cc01703c600e428d90e9028200dc226826b02c2113c037811f008200a201cc017001600e4226803703c63db403a811f024a00a41198041066201c203ac0370282078c0b2819f02c203e486e80748073002c01c808d943614e450b4039802e00e40f18f6d17b602143d280df06ea2a82042c0df208a1e1c70187890df61d5c33881e30432142c7a092350b3a044c2788585033e021416582cd052e0c240e7918b189e3e8c62d40398072005a03ac44d03c63db431b90610496032c038c07106a2200c146404d947214e451840398186303c29c8bf4802f005c00580390586003428e403980720d4c00b4039a17a005c1a981eb002e00e4005804d006e0504292810b028a07942a8827f088e4aec2ec8e4500de155411980cb048635fc8fc8ec3051d013600b80391e2600dc0a0804d011a01d44f5408d8016037c82287890eae1c841e882471afe47e488583c904a20d143cc83b10a8a1732026c0370282002c06f804d00eb0c3483080c100de0dea026c3a1007a01344e38460807b48a455f4039802e0d4c187403786ae0fd200bc039002e023472e803723ca003403a834b01be1a5c3c48757001a002c50690bb0d0240945cf816d087216348208e3d007a03a48848f8680eb221c4cf4037802e003401b83a500c726bc28f89b0806f005c72e800d074a023406f86970f121d5c01c800b006e08440d7912d246a16742c2803d02da150444a403da0821d340e740379cba003406f86970f0e380c00c8e31006e150444440339cba00cc1d282788067003440c4017a1ae00e400580df038600f401980e30d2e1e243ab83d10386038c34b87890f0e380c3c786b30ebe1d5c1d08a75006a29f42a08faf116608440f28017224e151495740178bb2005a019c03d00720734123806314be002c06f81c306161e243a48757006601d414e884680eb025c06f81c306161e1c701800b068e283410c9235174241fc4ee8545079211d448a40338066168a031c00b01be070c18587890742018c42384f5089200d2031c5f9099218041158a7e807b00e400580df007a070c07186970f121d5c3fa83d0809b064c51e403d8a4e070c12a80df048e01342eb86091bce180406f81c306161e243ab852700160dc40f58a3d1c2237b40fd8ee50dd61b9c01e83a1012e283c12880630a160a642788ba0807b29fc23082991b2e414401e821a809b00640f580df00160132031c6970f121d5c11e8f4114fd01360e1830b0f121d5c026809700ea48d42d1843900c626fa04bc6710b2d01d60268a0f043200ea019c0330b3501360e1830b0f0e380c3c4875707424c2433a804d00c628f42308a7909f60dba031ce3d20820eac0ab404d887208f42cd8a7f0b0a035423a81932302076a01cc14f1cba00341f740338ca20e8410c836309e62832005c00b000200e404080330016003402685fd1b5e178a026c00b007200641888f8b011a3c74108800d01be01343ad810d074a0f5491a882a809b002c01c8019062202ec78e800d049a319491f4039801619b40318f070002002c06f8e5b1e3a088c01c866d009a04840318f4d0bfa08440958074811b006400681b080eb00643788075246a30640708c1e80eb0064378814723ca04e4053806d1b2e101c81940638016000406f800b1cb63c7411180391cba084400c800d0376002c3368f9f01be002c72d8f1d044600e40908e5d042201340958019001a1bc403186970f121d5c2d184c1090a03841d288ef17bd018e006818e8067002c82f803280730484026834d0cda0df408289e88067002c72e8910801700e401986f71caa07c420b832b06360f8c005806300ea145c6c6805505b60b4c34882c5044a04944c340759caa0c6c1958e0b0405018e01c80330dee07c420b83e31caa0c6c19580f101360b6416b804300aa0b22005c03900661bdc00580f303e2105c1f283e31caa0c2406f80630a2e1b446c6851b0a4a25b437886970f121e3c3ab86b30a9639d425d863500ea1304840406380c600e4019800b01e607c420b83e507c6395418d85fd0a2212347da857e80c700e401981f1082e0f8c1f283c91caa0c6c19586f7001603cc10880f101360b6416b804300c6015634d865b0449010e246912d093500ce01c800b01e602dc06c81e300863fec05185991d1200cc41b81f31f7218e408f824921de1b1430a88ea806700e405b80d90086028c744832b03c63fec45e805500660b6c1698691058a04940464033801600e405b80a301b210fc02a804301be400474485990282078c7fd88bd02fe10141f1896d08b2185405682c505ca025c3c2863906fe390c01989a0815b188c877921a8147015400580df037a149c13a85fd0145010e06c80b700aa00e400580ad01a6010c026816481a7026c11882490c7102de02a8039016e03640f18ffb1d120cac0b383e3026a418413a40b780aa002c01c80f30a4e02b406c81e3016e034c1958275100e20dc7dc814b13723fd413240d980aa0452056c52721d2015400582bd01be04540bf80ad1c420b5c52b40d3816e0c2402a80df0072030c37881bd0d2e1e3c35986350976) (ReplayFast.packedGroup 6 0x49c51e4047808e0084022800b17e614fc2a08be31216079451e81f301aa05dc497805c808f008402282470ed240fc1f5804f008e17ec19485d7118e192a023c02106aa013c3b483eb0d16091c1ac82fd008a002c5f9820f0a82011c246890b03ca07cc3624047923605dc0238f7b2289013e00580450d1600843b48bf307d60bf42a0883b091a242c0f28a3d0292013a010c0190042018c022806d00162fcc19485410a7e0d4c05580a70b860f9c5f140ab8ca613b448540a78652003403983e709da04ba039c53f040e310c5498b5909b6329c068406380da0084022800b00c601cc06780ef07e607ba039c1370bb210fc329891b1ac6035a031c06d001a002c0318b8715062d546148c1d184a0d2433c858715721e743ab877d09d22802036c021048e01b419480ab0c161834039406d80321a2c1238359008a042c010800b17e601b42e185410a7e242c5f185fd03ca02740f980a711f901b6005804500422fcc5c38b55185230941e6810b180230a433d82470a8214fc4858be3013a17f4036819b06da3082042c7570e92168c1b184f28043011401080850fa6184430781bf019603a43bc924a810b00340058a8300160114010808517e60d4c0068b8716aa30a46008c1d0fe20d241e684db0b0e12d47fb87130a7e151405b8be303ca449a068c58706920eb2042c00d0216034404291fa81a3175c12383e70c16281409e81dd070e071c89340858c0203445aa8c291802287c0428c2081a32e9463e8b63029a31d41e6834914e1008600c800d00162a0c0058045004204dc612835318522d543f88b8701a2287a010c00b008a042c600800b008a042c0108bf316aa002c022810b185219ec123868b170e287c06c8c2101a2170c038883a81b308641a4870a81a30f34068402197e600346558c8d16522ddc33d83490a7e15043858c4712aa32a402884750206008430b8ad10996080a068d02123f902de5418b55143e242c10c811906c902be0f181f280df0c9412381412076197493c868d06b24a8c01b859903c607cc160815f0c71009619480250282091c2eb86390e7240fc6bf806f0506183430484b68157175c37f408584320212024c0490369029e7168467093102161a4867b0e1501c62c68051231d018e0058bf2808b002c0ca40398156162c51340339eea073c7c0864903820ee2010c6691c0e011475a401f9f023dd4302860702e2192440740178bea3dd423a82388017005c05d80af00fa003c040801f0016037c010822f00663c7417480391b1a145c6d7833d034100ce0058017001e007c010822f1e3a045400b9003006500e63e483a30fbd00ce00b802100660ba2010c0210016005c007800d0072363428b807f0f6e007406f8063025a406c14080a70fce22c41a18e5504320c240ec4063801e00346c685171b5e07c403f87b7017a02bc00e80df025a406c8168281032e12ec72a84170612069431a87750ea6411416786968043005c01c800f017a02bc041807d0042400c28b8445092a1e3426a4039802e00343da881c806b028c3fe8798802f005c0008085016e0d4c01a88b10746018a01ac017007202140f8800b016e08b428b891308fe15ac20280df006a411406c83f90f120c242ef80d1074601c475340d18e6608a2038c0710432142c0688dc281b307c406f8ed9253a0f241f0848d1cd61e62061c3e501b61f4c4db8ed880cf381c03340b7802e00e404281f1016e146c2be8ebb0a96153c4db8ed907c2123428b40b7802e0214489800b007209540f890ed080a037c1b880b70ce241143c4878f046a1acc06183a7067e1c5c1fc83850e7e08a40698a7f084208f2069d0450f1e1acc70b8103079212ec95e8ed88187037c0f880c303d20fe40698541077a22a2069c3bd1459030e06f90450f121c843ab81f121da19c410c850b1e8248d42ce8faf087213c42c280c301a61eec4938187031a3adc1c1807081a711d471e904103b6004c0da40c383e243b43e688a30d16091c43f835902fa24bc060c9b71ca902de042800b002e00e424480b7115a150451840b784320d4c0f890ed01be24141c2820118aa19d491a80b7055231da05bc35301be31ec05b80e110fe091c63940b798aa31ec33a80e1246a31cc63b858d020611d42fa8f5d0956266424640ad81960f841828d7e810b021401c8114810b005c042851b21d21a340a0844d1262113c2ad855f0195021601c8017010a037c82287890eae19c400580ad0b3200dc1c780b7043203044808541144d030629c85a6816f244491a859d1276161423a81da815b037c00580b70f52473c49290450f121d5c7d785870ce20e3c49480ad06c208641ef877d09b6289a05bd0450f121c8438686fb0eae0e3c488840d015a24042a08a270432142c0c2859d030e24ec2c289f91ead02b682287871c0614e429e8487123d021601c80170fe60aba01cc0170016037c0618039010a39543688f7705f2146c1e483e3014639d42a287990069028e07a80cb098e0cf201ac035074626f2042c039002e002c06f80850d2606f405181e30a3605040b0811304d61a3431b89310a8a156c05683c90d461e74846850b141502b620980fd1afd021600b919f01be028c82287890eae19c401c81e3001609d404282670a42085434090bb0b3a29fc50e8585039e01440ef8e0f10fd021606f90450f12))) (q (q (ReplayFast.packedGroup 6 0x2c1e587ef00be002c1e58c1500b602c45f9800100aa14e42a08c0d12161bdc0188a3c80bf016c0008a8300160f2a02dc05b00bb01740058b9500162b6c1cb8b8680bb002c77b8a5e80b7002c02d800d0f422bfa02dc00b001a1e8402d83991375016e005800d0f422e1a02ac05b0016015202dc3a30016272202acaff13760e54541404f8016258a023c49709260264222404380160024015403780fa020c24b403585320b1c7c29226805b2cac29c8b16804b05dc00ec69b0cba0f12005c02d0016007400680250fb220a41d28878805b0074012800b0ff620a41d08878804b00740278d8d00161ef42a08852803b007472e801d004a0034005889300be0e94247402580020076005801d00aa3052010c20906c9007601b8021003a00b401a800b008600943b340218016010c0108047242d010e01a801d005a3d6c87881b901d607b483080ac806f0d4c016401d805a0d4c0058767005a008401a800b003a010c04e85fd006e1fcc19281e3231602bc0378fb900ce041402d40438086017200bc4d9002d00b601a80710dee01ac005802d00e614fc416407180d6002c3b3402d805a31a2035c03500d6002c37b81ac80d7002c01a801d035a02742fe87f303c602bc8b48fb9043e047c035405da42e3242023c53d102d00d601a8071001621c201ac04f008e0574023804f00e2037c005805d038a173c03a86d10d963ddc3a7851b06460f2401a40758a2e002c06f83f90b9d0176023807101be013c00580b300ba1b443658f770fe6146c1e483e1006a173a02ec00b008e01c4059804f03e2037c28b84ef117a12342bf8545122638142e74047809e011c4ca805d0441011e02781f11eda002c027804700ea24ca023c04f008e013c03a80710016013c219800b018607c487680df09de1bc434b8789046a0e1403c8beb0a8223844a5894308a6034c4a240799452150445340738a7e3102038c00b1829017e005810880ab266c4da404f809e002c602404f8016210a021c539005900860108042808b206c24b404380163242016d1491739008629c800b18d1007600586be801f206c7dd400b8016003c72e848a801f0084005802d00fe003c00e807d0fba200404d8217073e20bc0218d8d03e21f1c09681808087002c010802d10021f741cf882f00fe02f405d80b90086078c39691f4808721cc29e87c6805b00640058a83009e0084016852d008a002c02180791c7e017c00580211c7e060c010804500f2170c0f28551224e17e426483e705e6032c2a291bb0cf61954766858914da411a021c045009e0084016800b008638fc02a805f830617ec0f2809d099207cc3f5838080ab002c010802d1c7e060c022802d004214b402781e50016010c71f80c10aa20744179851b09b6015428584f1010901560f291270cf615143ce869e80870084016800b1c7e060c0058021005a013c02280431c7e45cc29685fd013a0d4c02f82f30caa19ec26d8589106a06a43bd84bb06c22c4a027c00b004200b402788b880871b1c116833b013e010a027c5411c7d010e03c80aa805b0114010800b03e200b47ad8e5506360cac02180790bbe013c03882d900a9013e10b89cf0a7e029c4e14043808a07c4016841707c6002c0108e55063607c47ad80790bbe013c03880f11d1a0b64021891a80e334cc70480d0809f085c3fc402d808a07c4202856b0042002c11686c7009e1b2c7bb874f05f2028c2bf802d0a9620e2016c17f00f2177c0d5833d1b86034404380cd0126029423f8d7d1b361b7c0168088809f0114010800b00e2057406386c7045a07c487680cf0c02137448d84c9116e013c0834071804201e4022802102ba0084059800b0d8e011411681f121da177c06880730d1622f403882b71bae013e027814c816702cc94e40718d8e177c068858d00e2383c0e7407397e630942a08073112d031e2e186c703e243b406584dd0b12035c25386530b42031c3ae40d7818e1db2067c5db019e0346329843f1bb9033e6998f068197180419b40c78e4a1c4c380890b143e30840c28b54818325841cf8a1280e7255c039894c816f28dc29c8a2e8157177c6ed40a79c16089202fc09d00be2ff482040738ba219e41db87750c6609a412f406d8bea093a034c14d244e31d2033c2e305ce07fc15c4063994214e463e405180a217d423a80130132076c82084970cca09840aa8e271ee9016e1228f8102ea016a020c117157900860208021001601f403f885f0a823ff43e340418042002c8144021808a002c010804100ce216c0314067801a1494368822080c7002c0228021008207c487686f70186002c12a8371080a0ea438c86e10e2a3a1438b873f001a2fcc09b85d9080a15ac12a83710a8214fc052806300ce090c03480c70c5101a6246857f1f82372c3bb8dcd096218a2033cdc51dca371c1e7845f1b961ddc0348dcc80c7194c039404180820176123887f0d160504292844d00cd011e0f890ed048e21fc345835900ba05f402380c080bb1b2c7bb831f136e123430a87651ce9011e2a591b312550106123887f03e243b437b80c3001a011c5f98041009f150447288ab1182255c49a834904320e1433d870b09ba040c30b848c808f010448d4021808a00841e180450042011c0058bf30a8214fc4858be303ca027489a404780420114005804717e6150441d890b0992) (ReplayFast.packedGroup 6 0x192c00b85b500d605ec2d280fb01ca033421c86af00223df4316869b0006084c09680051a2e062c67c400580420ff46a88d411a6e32f4252825b000a0242010c0211a6a32e415f80a08043095c0fb82eb04763a84383831701fe344465d8d431a8a072c04540039a5a32dc6918d290006347a00ec69b0cba0efa00cc5f908ea03b427e83b300ce05e430382ef10361f2a008c00f000e17e400c80250022007430886e50042048c40d40218bf20784325401d8032001c2fc800f004a0044379878b003a0cd419088dd103613140bc801f0a661bb40fc401d800e17e4007802500320044379878b0c96007400f8e971035007e0bc83c713ed0076266867f060e14cc0bc881a802f17e47b888dc8023175c00c80070bf2004400b8f71149a237200bc5f90032004424b8493009600dc2228ef5004e0cbc2a680168037384c2974019801e17e4009cf7d067214ac00e400f801e11d42fc801b222a1a6c32e83c10d4e17e47be800f08ea001c00d869b0cba40e415591151b421c44236801908e219746d0865d2072004c155808110363bbc2eb84451f760dcc41c804e803714ac34d866d06710066003800f08ea17e42389115003211b400d864b0416004c6d0880501ce11147dd401b800e003c23a85f9222a0064155820b0102368440d401986020ad2007c5f90d3617e432d89f70a5e003c00c8496801f196c29789f7001e006626683b8801f196c3cf866d0a6a05ec0d180070d5e0eec04085f90c5a11fc46e8493016a033407380e5011e192c07d800f0bc218041588029083a176c12a801b003e0064029892319e233dc6798cf905da01ec24f81a70e8500666638cbd197e3314661807b093e016400c401f8d6a1af4397870908d235443b78d58803733b465a8d151a2e00bc03282f508d1003e3f282b4800f17e400f800f13fe1a6c003801b05ce0b8404a83b88037003c2fc869b20be04444ff801f00360a8416a80448037001c32e81110bf20b8c1df80950cfd00462648016801f007c2fc852b08da003c34d865d000e36841e083c50fc20254266801a801f007c238846d0a56020c2fc802300220d7409f8da1078a1f843c882a1012a0b9c896800e803f407c00f852f0cb63c1a00fc1f520be0ce200dc5f905c60b9c7dd82a5136500560138015046500663b780770e05005e00f801707320e4c00d40178032007c1b8801700562efa00dc01f06e2005c00c802b008200341294019802e2f6c2fa80210c063df400f801903fa0e4c1204019887a2f6c2fa802100360af403c8f7d0c2611d406a801f00320e4c2308071143a09b42e280470e4612ec0cc4019802e2f6c2fa8f7d003e00641cb8bbe80432f6c00d82bd087a01e400f8017005a003403a801f002e00844f58393007900b6016801f002e09441cc804c805b007c00b802113d60e6404b4021803e01bc5ed401f8016075200cc03b002f002c00c801f001a27b405f8016803f01cc00cc00b0032005c0048a4314d610f400d82bd00f202141e9801713ba01bc3ce801f0e42097200bc0170002010200bc01721a1007e2808c8e802f00e434d8e13247e10f400d82bd23ea01e42b880170f7e00841e4801f00c60f4c005802c803f195c2d64017803e10f400d82bd007247d403c835f01aa11d403e803500a2046c00b8505083e00a40e782ad01ba1a6c32d86570c7e00ca00bc01b0432005c699869a802f47d400b826f039d005e21e91f508ea006c15e80790ae20d240408e0f0bda0acc105801715a204c43308563038e0e24031806f15fd005e8fa801b0432017c0808c1d00c6005c33c8e92806b079c0db401f887a00e400d82bd23ea01e42b88349043210f48fa8e13247e006c15e80790ae2007c1e4803503221efa01ac26108ea180c303803315a2206c036401f887a47d4709923f007e00d400f86070c6e0ddc0364035887a006c15e91f500f215c43df9271006900fe307803f108101364cb8539132500e600d8219087a0af48fa80790bea15c43df8039058e1bf437c870f0e7a1d441b28fd109e201a201cc01b23ea10f415e80790ae217d43df929b0043162414c83490885006e0058039011a17f421e804d003611d401881b300421e2c20484ad1c12196c32c8f7515a226640948734804317f417d901503ce075c080401b807202342fe804d087a006c70490150cb6197432b834f007e05bc4b680568037013400d8a6b0012018a00dc04d00360024016867d00c215c41e981c90041018621e8177004300b43c5843d0072023404e804d031226340ce81d7022601fc04380c906361c9c81b829f058211c414b82a1042201842b8804100424b7a043c2710db206ca00dc01b148502161318b5c80ff00e488e808c8037013421e803921a2006c0b94071956a14e454d4039809a01c401c4073801601cc4964071801624b403880738dea0e5400089ec80e30ccc21e404d80160134474807123e901360268539001645ac03f804d0a72002c58b8073177d01fe026853900161fa2026c04d0bfa002c7be827680e700341cc825280e30e6c496404d803202dc21e803900f201c4507804d00e60dc4211802a80fb05d42728f8080f300c4106407588c20e4c1284073801615ba038ca070a722822037c67d07a61a843ce872125be05a4754406b8a6a41a44c3406782f602a202fcf0d08b9016e255835a80ab)) (q (ReplayFast.packedGroup 3 0x40028a7a8003002c57b800d00022352002c00b15ee0e5c60a4003800e000c2fc800502ee00c40094005800617e47be8007001e11d4002400f800617e4003800f002214ac009c69b0cba38e2008c007000617e47be8005802a17e4002912d0925003e2fc8f7d0672006a002c5f9225a012424c40038bf2003c00c8013001e1eac0018005099a03140bc801f00b614ca002c0031036003c00c80110bf23df400e83db009d000e0078019002217e40038025092e2374073864b0006001489484a2800b001c2fc800f004a237400180050d4e0072002c52f20d20de2001c5f9092e124c025800f000e006401288dd01ce) (ReplayFast.packedGroup 1 0x3000a010c000400580aa000400185f3001600247be805c8007015400280030fdd001600580b08003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27555 : (runProg 6 (evenMask 217) (s27555,get4 s27555 0) p27555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h94 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4308 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5219,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1604,(R (R (R Z5678 u36 36) u100 100) u124 124),Z1604,Z1604⟩,(R u119 Z2852 119)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4904,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1003,(R (R Z5360 u36 36) u100 100),Z1003,Z1003⟩,⟨Z1925,(R Z5800 u124 124),Z1925,Z1925⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4995 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5453 u36 36) u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,Z3534⟩,⟨⟨Z653,(R Z5092 u106 106),Z653,Z653⟩,⟨Z1379,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1379,Z1379⟩,⟨(R Z2505 u128 128),Z6814,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4432 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z892,(R Z5258 u106 106),Z892,Z892⟩,⟨(R u1 Z1666 1),(R (R (R Z5703 u36 36) u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u119 Z2872 119)⟩,⟨⟨Z295,(R (R Z4925 u36 36) u100 100),Z295,Z295⟩,⟨Z1051,(R Z5379 u106 106),Z1051,Z1051⟩,⟨(R u7 Z1984 7),(R Z5852 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R u76 Z469 76),(R Z5014 u106 106),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1215,(R Z5479 u124 124),Z1215,Z1215⟩,⟨Z2248,Z6354,Z2248,Z2248⟩,Z3591⟩,⟨⟨Z705,Z5118,Z705,Z705⟩,⟨(R u28 Z1407 28),(R Z5613 u106 106),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6988,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4508 u36 36) u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z947,(R Z5312 u124 124),Z947,Z947⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5741 u114 114) u124 124),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u119 Z2914 119)⟩,⟨⟨(R u71 Z328 71),(R Z4950 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,(R Z5405 u114 114),Z1079,Z1079⟩,⟨(R Z2055 u36 36),Z5998,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3372⟩,⟨⟨(R u76 Z529 76),Z5041,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1233,(R Z5515 u114 114),Z1233,Z1233⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6450,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3665⟩,⟨⟨(R u71 Z746 71),Z5141,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5637,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2663,Z7393,Z2663,Z2663⟩,Z4108⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4586 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5341,Z976,Z976⟩,⟨(R Z1816 u100 100),(R Z5773 u106 106),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),(R Z4973 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z5434,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3471⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5071 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1290 28),(R Z5548 u106 106),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u109 Z2441 109),Z6614,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3787⟩,⟨⟨(R u76 Z795 76),(R Z5182 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1584,(R (R Z5660 u36 36) u100 100),Z1584,Z1584⟩,⟨Z2719,Z7584,Z2719,Z2719⟩,(R (R Z4206 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4324 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5228,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u28 Z1612 28),(R (R Z5689 u36 36) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u119 Z2856 119)⟩,⟨⟨Z269,(R (R Z4909 u36 36) u100 100),Z269,Z269⟩,⟨Z1012,Z5364,Z1012,Z1012⟩,⟨Z1954,Z5807,Z1954,Z1954⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4999 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5462 u124 124),Z1182,Z1182⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,Z3550⟩,⟨⟨Z663,Z5098,Z663,Z663⟩,⟨(R Z1389 u92 92),(R (R Z5597 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u57 Z2512 57),Z6861,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4448 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,(R (R Z5271 u106 106) u114 114),Z904,Z904⟩,⟨(R u65 Z1694 65),(R (R (R Z5707 u36 36) u100 100) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2876 119)⟩,⟨⟨(R u7 Z314 7),Z4934,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1058,(R Z5384 u114 114),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z5869 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z480 76),(R Z5018 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1221,Z5491,Z1221,Z1221⟩,⟨(R u109 Z2334 109),Z6374,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R Z5125 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5618,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2634 u55 55),Z7054,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4554 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R Z5317 u106 106),Z958,Z958⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5754 u106 106),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,Z2923⟩,⟨⟨(R u71 Z332 71),Z4955,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5412,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2070,Z6014,Z2070,Z2070⟩,Z3384⟩,⟨⟨(R u76 Z573 76),(R (R Z5045 u114 114) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1242 57),(R (R Z5523 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z2428 109),Z6478,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3708⟩,⟨⟨Z758,(R (R Z5151 u106 106) u114 114),Z758,Z758⟩,⟨Z1553,(R Z5642 u114 114),Z1553,Z1553⟩,⟨Z2670,Z7466,Z2670,Z2670⟩,Z4124⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4614 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z981 28),(R Z5346 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1896 u45 45),(R (R (R Z5777 u106 106) u114 114) u124 124),(R Z1896 u45 45),(R Z1896 u45 45)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z364 71),Z4980,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z5440,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2141 46),Z6090,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3498⟩,⟨⟨Z599,Z5077,Z599,Z599⟩,⟨(R (R Z1336 u92 92) u94 94),Z5556,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2452,Z6654,Z2452,Z2452⟩,Z3805⟩,⟨⟨Z799,Z5191,Z799,Z799⟩,⟨Z1589,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1589,Z1589⟩,⟨Z2751,Z7639,Z2751,Z2751⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4362 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z5243,Z864,Z864⟩,⟨Z1640,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1640,Z1640⟩,(R u119 Z2860 119)⟩,⟨⟨Z287,Z4914,Z287,Z287⟩,⟨(R Z1020 u92 92),Z5370,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1969,(R (R Z5841 u114 114) u124 124),Z1969,Z1969⟩,(R u28 Z3080 28)⟩,⟨⟨Z436,Z5005,Z436,Z436⟩,⟨Z1200,(R Z5468 u106 106),Z1200,Z1200⟩,⟨Z2237,Z6302,Z2237,Z2237⟩,Z3568⟩,⟨⟨Z680,Z5102,Z680,Z680⟩,⟨Z1393,Z5603,Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4474 u36 36) u100 100) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z914 u114 114),(R Z5276 u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1701 65),(R Z5713 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,(R Z5388 u124 124),Z1067,Z1067⟩,⟨(R u71 Z2018 71),Z5962,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3328⟩,⟨⟨(R Z514 u12 12),(R Z5023 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1225,(R (R Z5497 u114 114) u124 124),Z1225,Z1225⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6390,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R (R Z5129 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5622,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u119 Z2644 119),Z7150,(R u119 Z2644 119),(R u119 Z2644 119)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4566 u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,Z5323,Z968,Z968⟩,⟨(R Z1789 u36 36),(R Z5758 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z336 7),(R Z4960 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z5416,Z1105,Z1105⟩,⟨(R Z2077 u100 100),Z6034,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3424⟩,⟨⟨(R u76 Z579 76),(R Z5052 u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1270 121),(R (R Z5528 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2432,Z6510,Z2432,Z2432⟩,Z3756⟩,⟨⟨(R Z781 u12 12),(R Z5156 u106 106),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1564,Z5649,Z1564,Z1564⟩,⟨Z2679,Z7490,Z2679,Z2679⟩,Z4140⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4666 u124 124),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z986,Z5351,Z986,Z986⟩,⟨(R u109 Z1902 109),(R (R Z5781 u106 106) u124 124),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z368 71),(R Z4985 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5444 u36 36) u100 100) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2154 46),Z6126,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3505⟩,⟨⟨(R u109 Z629 109),(R Z5082 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1341,Z5571,Z1341,Z1341⟩,⟨Z2472,Z6690,Z2472,Z2472⟩,Z3826⟩,⟨⟨(R u76 Z803 76),(R Z5198 u106 106),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1594,(R (R (R Z5669 u36 36) u100 100) u106 106),Z1594,Z1594⟩,⟨(R Z2770 u125 125),Z7792,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4268 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z5249 u36 36) u100 100),Z882,Z882⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5698 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u119 Z2865 119)⟩,⟨⟨Z291,Z4921,Z291,Z291⟩,⟨Z1032,(R Z5375 u106 106),Z1032,Z1032⟩,⟨(R Z1975 u110 110),(R Z5848 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3204 126)⟩,⟨⟨Z459,Z5009,Z459,Z459⟩,⟨Z1209,(R Z5472 u106 106),Z1209,Z1209⟩,⟨Z2241,Z6334,Z2241,Z2241⟩,Z3583⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5114,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1399 28),(R Z5608 u106 106),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2576,Z6955,Z2576,Z2576⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4488 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,Z5297,Z938,Z938⟩,⟨Z1712,(R Z5723 u124 124),Z1712,Z1712⟩,(R u119 Z2907 119)⟩,⟨⟨(R u71 Z324 71),Z4943,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1074,Z5399,Z1074,Z1074⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5978,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3353⟩,⟨⟨(R u76 Z522 76),Z5037,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1229,Z5507,Z1229,Z1229⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6414,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3649⟩,⟨⟨(R u71 Z739 71),(R (R Z5135 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1485,Z5633,Z1485,Z1485⟩,⟨(R u119 Z2652 119),Z7288,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z4096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4574 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5328 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1808,(R Z5769 u106 106),Z1808,Z1808⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),Z4966,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1115,(R Z5425 u114 114),Z1115,Z1115⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,Z3430⟩,⟨⟨(R u76 Z587 76),Z5058,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u121 Z1277 121),(R Z5540 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2437,Z6578,Z2437,Z2437⟩,Z3778⟩,⟨⟨Z788,(R Z5176 u124 124),Z788,Z788⟩,⟨Z1580,(R (R Z5654 u36 36) u100 100),Z1580,Z1580⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z7518,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4688 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,(R (R Z5356 u36 36) u100 100),Z997,Z997⟩,⟨(R u109 Z1911 109),(R (R Z5786 u106 106) u124 124),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z3029 57)⟩,⟨⟨Z387,Z4990,Z387,Z387⟩,⟨(R u71 Z1163 71),(R (R Z5449 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2194,Z6150,Z2194,Z2194⟩,Z3527⟩,⟨⟨(R u109 Z641 109),Z5087,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u28 Z1347 28),(R (R Z5587 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2498,Z6793,Z2498,Z2498⟩,Z3830⟩,⟨⟨(R u1 Z817 1),(R (R Z5210 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1600,(R (R (R Z5674 u36 36) u100 100) u114 114),Z1600,Z1600⟩,(R u126 Z2812 126),(R Z4290 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4310,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5221,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1605,(R (R Z5679 u36 36) u100 100),Z1605,Z1605⟩,(R u119 Z2853 119)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4905,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1006,(R (R (R Z5361 u36 36) u100 100) u124 124),Z1006,Z1006⟩,⟨Z1931,Z5801,Z1931,Z1931⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5454 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,Z6198,Z2221,Z2221⟩,Z3545⟩,⟨⟨Z654,Z5093,Z654,Z654⟩,⟨Z1384,(R (R Z5593 u36 36) u100 100),Z1384,Z1384⟩,⟨(R (R Z2506 u110 110) u128 128),Z6816,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z5261,Z895,Z895⟩,⟨(R u1 Z1672 1),(R (R Z5704 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u119 Z2873 119)⟩,⟨⟨Z296,Z4926,Z296,Z296⟩,⟨Z1053,(R (R Z5380 u106 106) u124 124),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R (R Z5855 u114 114) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z472,(R (R Z5015 u106 106) u114 114),Z472,Z472⟩,⟨Z1217,(R Z5488 u114 114),Z1217,Z1217⟩,⟨Z2254,Z6358,Z2254,Z2254⟩,Z3594⟩,⟨⟨(R u7 Z707 7),Z5120,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1409 28),(R Z5614 u106 106),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6990,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4510 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z948,Z5314,Z948,Z948⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5745 u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2916⟩,⟨⟨(R u71 Z329 71),Z4951,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R (R Z5406 u114 114) u124 124),Z1082,Z1082⟩,⟨Z2058,Z6002,Z2058,Z2058⟩,Z3373⟩,⟨⟨Z535,(R Z5042 u114 114),Z535,Z535⟩,⟨Z1234,Z5517,Z1234,Z1234⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6466,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3689⟩,⟨⟨(R u71 Z748 71),(R Z5146 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5639 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2666,Z7409,Z2666,Z2666⟩,Z4112⟩⟩,⟨⟨⟨Z141,(R Z4588 u106 106),Z141,Z141⟩,⟨(R u28 Z978 28),(R Z5342 u106 106),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1817,(R (R Z5774 u106 106) u114 114),Z1817,Z1817⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z361 71),Z4975,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5436,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6078,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3472⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5073,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1302 28),(R (R Z5549 u106 106) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2443 109),Z6622,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3789⟩,⟨⟨(R u76 Z796 76),Z5184,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1585,(R (R (R Z5661 u36 36) u100 100) u124 124),Z1585,Z1585⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7586,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4330 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z5235 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R (R Z5690 u36 36) u100 100),Z1614,Z1614⟩,(R u119 Z2857 119)⟩,⟨⟨Z270,Z4910,Z270,Z270⟩,⟨Z1015,Z5366,Z1015,Z1015⟩,⟨Z1957,Z5810,Z1957,Z1957⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5000 u36 36) u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1193,(R Z5464 u106 106),Z1193,Z1193⟩,⟨Z2233,Z6238,Z2233,Z2233⟩,Z3563⟩,⟨⟨(R u46 Z665 46),Z5099,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1390 u92 92),(R Z5598 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2518 57),Z6879,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3860⟩⟩,⟨⟨⟨Z35,Z4456,Z35,Z35⟩,⟨Z911,(R Z5272 u106 106),Z911,Z911⟩,⟨(R u65 Z1695 65),(R Z5710 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u119 Z2877 119)⟩,⟨⟨(R u7 Z315 7),(R Z4935 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1060,Z5385,Z1060,Z1060⟩,⟨(R u71 Z2012 71),(R Z5872 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3318⟩,⟨⟨Z483,(R (R Z5019 u106 106) u124 124),Z483,Z483⟩,⟨Z1222,(R Z5492 u124 124),Z1222,Z1222⟩,⟨(R u109 Z2336 109),Z6378,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3617⟩,⟨⟨(R u7 Z716 7),Z5126,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1447,(R Z5619 u114 114),Z1447,Z1447⟩,⟨(R Z2635 u55 55),Z7056,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z964,Z5318,Z964,Z964⟩,⟨Z1765,(R (R Z5755 u106 106) u114 114),Z1765,Z1765⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z333 71),(R Z4956 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5413 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2071,Z6018,Z2071,Z2071⟩,Z3390⟩,⟨⟨(R u76 Z574 76),(R Z5046 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1248 57),(R (R Z5525 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 Z2429 109),Z6486,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3716⟩,⟨⟨Z761,(R Z5153 u106 106),Z761,Z761⟩,⟨Z1554,Z5643,Z1554,Z1554⟩,⟨Z2671,Z7472,Z2671,Z2671⟩,Z4126⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4618,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z982,Z5348,Z982,Z982⟩,⟨Z1898,(R (R Z5778 u106 106) u114 114),Z1898,Z1898⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z365 71),(R Z4981 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5441 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2147 46),Z6094,(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3500⟩,⟨⟨Z620,(R Z5078 u106 106),Z620,Z620⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5557 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,Z3806⟩,⟨⟨Z800,(R Z5192 u124 124),Z800,Z800⟩,⟨Z1590,(R (R (R (R Z5666 u36 36) u100 100) u106 106) u114 114),Z1590,Z1590⟩,⟨(R u119 Z2757 119),Z7641,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z875,(R Z5245 u124 124),Z875,Z875⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R (R Z5695 u36 36) u100 100) u114 114),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R u119 Z2862 119)⟩,⟨⟨Z288,(R Z4915 u114 114),Z288,Z288⟩,⟨(R Z1021 u92 92),(R Z5371 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1971 u110 110),(R Z5842 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u28 Z3081 28)⟩,⟨⟨Z440,(R Z5006 u114 114),Z440,Z440⟩,⟨Z1203,(R Z5469 u106 106),Z1203,Z1203⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,Z3570⟩,⟨⟨Z683,(R Z5105 u106 106),Z683,Z683⟩,⟨(R u28 Z1395 28),Z5604,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u121 Z2550 121),Z6920,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4476 u36 36) u100 100) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u114 114),Z5282,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5714 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨(R u71 Z320 71),(R (R Z4940 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,Z5389,Z1070,Z1070⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5966,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3335⟩,⟨⟨(R Z515 u12 12),Z5024,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1226,(R Z5498 u114 114),Z1226,Z1226⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6394,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R (R Z5131 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5623 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u119 Z2645 119),Z7168,(R u119 Z2645 119),(R u119 Z2645 119)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4568 u106 106) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5324,Z969,Z969⟩,⟨(R Z1790 u36 36),(R (R Z5759 u106 106) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z337 7),Z4963,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1106,(R Z5417 u124 124),Z1106,Z1106⟩,⟨(R Z2079 u100 100),Z6038,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3425⟩,⟨⟨(R u76 Z581 76),Z5053,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1271 121),(R (R Z5529 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2433,Z6514,Z2433,Z2433⟩,Z3763⟩,⟨⟨(R Z784 u12 12),Z5158,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1566,(R Z5650 u124 124),Z1566,Z1566⟩,⟨Z2681,Z7499,Z2681,Z2681⟩,(R (R Z4142 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4668 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z987 28),(R (R Z5352 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1903,(R Z5782 u106 106),Z1903,Z1903⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z369 71),Z4986,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1146 7),(R (R Z5445 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2160 u58 58),Z6134,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3506⟩,⟨⟨Z631,Z5084,Z631,Z631⟩,⟨(R u28 Z1342 28),(R (R Z5575 u114 114) u124 124),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2485,Z6694,Z2485,Z2485⟩,Z3827⟩,⟨⟨Z804,Z5201,Z804,Z804⟩,⟨Z1595,(R (R (R (R Z5670 u36 36) u100 100) u106 106) u124 124),Z1595,Z1595⟩,⟨(R u126 Z2800 126),Z7813,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4422 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z885,(R (R Z5251 u36 36) u100 100),Z885,Z885⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5699 u36 36) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u119 Z2866 119)⟩,⟨⟨Z292,Z4922,Z292,Z292⟩,⟨Z1044,(R (R Z5376 u106 106) u114 114),Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z5849,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z460,(R Z5010 u124 124),Z460,Z460⟩,⟨Z1210,Z5474,Z1210,Z1210⟩,⟨Z2242,Z6338,Z2242,Z2242⟩,Z3585⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5115 u36 36) u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1401 28),(R Z5610 u106 106),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6957,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R (R Z5301 u114 114) u124 124),Z940,Z940⟩,⟨Z1729,(R Z5732 u114 114),Z1729,Z1729⟩,(R u119 Z2908 119)⟩,⟨⟨(R u71 Z325 71),Z4945,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1075,Z5400,Z1075,Z1075⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,Z3355⟩,⟨⟨(R u76 Z523 76),Z5038,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1230,(R (R Z5509 u36 36) u100 100),Z1230,Z1230⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6430,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3651⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5136 u36 36) u100 100) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1487,Z5634,Z1487,Z1487⟩,⟨Z2655,Z7293,Z2655,Z2655⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4576 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R Z5330 u106 106),Z973,Z973⟩,⟨(R Z1813 u100 100),(R Z5770 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4967 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,(R (R Z5431 u36 36) u100 100),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6054,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3441⟩,⟨⟨(R u76 Z590 76),(R (R Z5061 u36 36) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u121 Z1279 121),(R Z5544 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2438 109),Z6586,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3780⟩,⟨⟨(R u76 Z790 76),Z5177,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1581,(R (R Z5656 u36 36) u100 100),Z1581,Z1581⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z7520,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4690 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,(R (R (R Z5357 u36 36) u100 100) u114 114),Z999,Z999⟩,⟨(R u109 Z1914 109),(R Z5787 u106 106),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4991 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5450 u36 36) u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,Z3528⟩,⟨⟨(R u109 Z644 109),Z5089,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u28 Z1349 28),(R (R (R Z5588 u36 36) u100 100) u106 106),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6795,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3833⟩,⟨⟨(R u1 Z823 1),(R Z5212 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1601,(R (R Z5675 u36 36) u100 100),Z1601,Z1601⟩,(R u126 Z2813 126),(R Z4292 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5223 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,(R (R (R Z5687 u36 36) u100 100) u114 114),Z1606,Z1606⟩,(R u119 Z2854 119)⟩,⟨⟨Z247,Z4906,Z247,Z247⟩,⟨Z1008,(R (R Z5362 u36 36) u100 100),Z1008,Z1008⟩,⟨Z1937,(R Z5802 u114 114),Z1937,Z1937⟩,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4997 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5457,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,Z3546⟩,⟨⟨Z657,Z5095,Z657,Z657⟩,⟨Z1386,(R (R Z5595 u36 36) u100 100),Z1386,Z1386⟩,⟨Z2507,Z6835,Z2507,Z2507⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,Z5267,Z901,Z901⟩,⟨(R u65 Z1689 65),(R (R (R Z5705 u36 36) u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u119 Z2874 119)⟩,⟨⟨(R u7 Z304 7),(R Z4927 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,(R Z5381 u106 106),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R (R Z5858 u114 114) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨(R u76 Z477 76),(R Z5016 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1219,Z5489,Z1219,Z1219⟩,⟨(R u76 Z2275 76),Z6366,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3596⟩,⟨⟨(R u7 Z710 7),(R Z5121 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1412 28),(R (R Z5615 u106 106) u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2613,Z7014,Z2613,Z2613⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4516 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z950,(R (R Z5315 u36 36) u100 100),Z950,Z950⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5746,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,Z2917⟩,⟨⟨(R u71 Z330 71),Z4953,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z5407 u114 114),Z1088,Z1088⟩,⟨Z2059,Z6006,Z2059,Z2059⟩,Z3375⟩,⟨⟨Z538,(R Z5043 u114 114),Z538,Z538⟩,⟨Z1235,(R (R Z5521 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z5148 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5640 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2667,Z7421,Z2667,Z2667⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4594,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z979 28),Z5343,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1871,(R (R Z5775 u106 106) u114 114),Z1871,Z1871⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z362 71),(R Z4977 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R Z5437 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6082,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3488⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5075,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5550 u106 106),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2444,Z6638,Z2444,Z2444⟩,Z3801⟩,⟨⟨(R u76 Z797 76),(R Z5188 u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1586,(R (R Z5662 u36 36) u100 100),Z1586,Z1586⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7601,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4334,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5237 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1623 28),(R (R (R Z5691 u36 36) u100 100) u124 124),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u119 Z2858 119)⟩,⟨⟨Z271,(R Z4911 u106 106),Z271,Z271⟩,⟨(R Z1017 u92 92),(R Z5367 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1960,(R Z5814 u124 124),Z1960,Z1960⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z5001 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1195,(R Z5466 u106 106),Z1195,Z1195⟩,⟨Z2234,Z6286,Z2234,Z2234⟩,Z3564⟩,⟨⟨(R u46 Z670 46),(R Z5100 u124 124),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1391 u92 92),Z5601,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2544 121),Z6887,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4462 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z912 u114 114),(R Z5274 u106 106),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1698 65),(R (R Z5711 u106 106) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2878⟩,⟨⟨(R u7 Z317 7),Z4936,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1062,Z5386,Z1062,Z1062⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5954,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3319⟩,⟨⟨(R Z491 u106 106),(R Z5020 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1223,Z5493,Z1223,Z1223⟩,⟨(R u109 Z2339 109),Z6382,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3619⟩,⟨⟨(R u7 Z719 7),(R (R Z5127 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,Z5620,Z1461,Z1461⟩,⟨(R u119 Z2640 119),Z7068,(R u119 Z2640 119),(R u119 Z2640 119)⟩,(R (R Z4074 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4562 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z966,Z5320,Z966,Z966⟩,⟨(R Z1787 u36 36),(R Z5756 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,Z4957,Z334,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),Z5414,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2072,Z6022,Z2072,Z2072⟩,Z3412⟩,⟨⟨(R u76 Z576 76),(R Z5049 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1265 121),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u109 Z2430 109),Z6502,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3719⟩,⟨⟨(R Z779 u12 12),(R Z5154 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1557,Z5647,Z1557,Z1557⟩,⟨Z2675,Z7477,Z2675,Z2675⟩,Z4128⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4620,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z984 28),Z5349,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1899 109),(R Z5779 u106 106),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4982,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5442,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2149 46),Z6110,(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3501⟩,⟨⟨(R Z621 u45 45),Z5079,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1339 u94 94),(R Z5566 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2459,Z6674,Z2459,Z2459⟩,Z3809⟩,⟨⟨(R u76 Z801 76),Z5193,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1591,(R (R (R Z5667 u36 36) u100 100) u106 106),Z1591,Z1591⟩,⟨(R u119 Z2758 119),Z7683,(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4376 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z877,Z5246,Z877,Z877⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R (R Z5696 u36 36) u100 100) u114 114) u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u119 Z2863 119)⟩,⟨⟨Z289,Z4917,Z289,Z289⟩,⟨(R Z1022 u92 92),Z5372,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1972 u110 110),Z5844,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u28 Z3091 28)⟩,⟨⟨Z450,Z5007,Z450,Z450⟩,⟨Z1205,(R Z5470 u106 106),Z1205,Z1205⟩,⟨Z2239,Z6326,Z2239,Z2239⟩,Z3581⟩,⟨⟨Z689,Z5106,Z689,Z689⟩,⟨(R u28 Z1396 28),Z5605,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u121 Z2551 121),Z6932,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4478 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z916 u114 114),(R Z5283 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1704 65),(R (R Z5715 u106 106) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),Z4941,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,(R Z5397 u114 114),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z5970,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3351⟩,⟨⟨(R Z517 u12 12),(R Z5027 u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1227,(R Z5501 u124 124),Z1227,Z1227⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6402,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1473 u61 61),Z5624,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u119 Z2646 119),Z7223,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4570 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z5325 u124 124),Z970,Z970⟩,⟨Z1802,(R Z5760 u106 106),Z1802,Z1802⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z338 7),(R Z4964 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R (R Z5419 u36 36) u100 100),Z1108,Z1108⟩,⟨(R Z2081 u100 100),Z6042,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3427⟩,⟨⟨(R u76 Z583 76),(R Z5054 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1274 121),(R (R (R Z5530 u36 36) u100 100) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2434,Z6518,Z2434,Z2434⟩,Z3775⟩,⟨⟨(R u76 Z785 76),(R Z5163 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1568,(R Z5652 u124 124),Z1568,Z1568⟩,⟨Z2684,Z7508,Z2684,Z2684⟩,Z4148⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4682 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z988 28),(R (R (R Z5353 u36 36) u100 100) u106 106),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1905 109),(R (R Z5784 u106 106) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z370 71),Z4987,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R (R Z5447 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,Z3519⟩,⟨⟨(R u109 Z632 109),Z5085,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 Z1344 28),(R Z5576 u114 114),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2487,Z6702,Z2487,Z2487⟩,Z3828⟩,⟨⟨Z808,Z5207,Z808,Z808⟩,⟨Z1597,(R (R (R Z5671 u36 36) u100 100) u106 106),Z1597,Z1597⟩,⟨(R u126 Z2806 126),Z7844,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4424 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R (R Z5255 u36 36) u100 100),Z887,Z887⟩,⟨Z1659,(R (R (R Z5700 u36 36) u100 100) u124 124),Z1659,Z1659⟩,(R u119 Z2868 119)⟩,⟨⟨Z293,Z4923,Z293,Z293⟩,⟨Z1046,(R Z5377 u106 106),Z1046,Z1046⟩,⟨Z1977,(R Z5850 u124 124),Z1977,Z1977⟩,Z3211⟩,⟨⟨(R Z461 u12 12),Z5011,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1212,(R Z5475 u114 114),Z1212,Z1212⟩,⟨Z2243,Z6342,Z2243,Z2243⟩,Z3586⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5116,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1403 28),(R (R Z5611 u106 106) u114 114),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6978,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4504 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,Z5307,Z942,Z942⟩,⟨(R Z1734 u36 36),Z5733,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u119 Z2910 119)⟩,⟨⟨(R u71 Z326 71),(R Z4946 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1076,(R Z5401 u124 124),Z1076,Z1076⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,Z3357⟩,⟨⟨(R u76 Z525 76),Z5039,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1231,(R Z5511 u106 106),Z1231,Z1231⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6434,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R (R Z5137 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1490,Z5635,Z1490,Z1490⟩,⟨(R u119 Z2657 119),Z7295,(R u119 Z2657 119),(R u119 Z2657 119)⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4582 u106 106) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z5333,Z974,Z974⟩,⟨(R Z1814 u100 100),(R Z5771 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z342 7),(R Z4969 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,Z5432,Z1121,Z1121⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6066,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3443⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5063 u106 106),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u121 Z1280 121),(R (R Z5545 u106 106) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2439 109),Z6594,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3783⟩,⟨⟨(R u76 Z791 76),(R Z5180 u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1582,(R (R (R Z5657 u36 36) u100 100) u114 114),Z1582,Z1582⟩,⟨(R (R Z2717 u100 100) u124 124),Z7544,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4712,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1000,(R (R Z5358 u36 36) u100 100),Z1000,Z1000⟩,⟨Z1920,(R (R Z5788 u106 106) u124 124),Z1920,Z1920⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4992 u36 36) u100 100) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R Z5451 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,Z3530⟩,⟨⟨Z646,(R (R Z5090 u36 36) u100 100),Z646,Z646⟩,⟨Z1358,(R (R Z5589 u36 36) u100 100),Z1358,Z1358⟩,⟨(R (R Z2503 u110 110) u128 128),Z6804,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3835⟩,⟨⟨(R u65 Z840 65),Z5215,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1602,(R (R Z5676 u36 36) u100 100),Z1602,Z1602⟩,(R u126 Z2818 126),Z4298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4322 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5225 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1611 28),(R (R Z5688 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u119 Z2855 119)⟩,⟨⟨Z268,Z4908,Z268,Z268⟩,⟨Z1009,(R Z5363 u106 106),Z1009,Z1009⟩,⟨(R u46 Z1942 46),(R Z5806 u114 114),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4998 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5458 u114 114),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2224,Z6226,Z2224,Z2224⟩,Z3547⟩,⟨⟨(R u46 Z659 46),(R Z5096 u114 114),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1388 u92 92),(R (R (R Z5596 u36 36) u100 100) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2509 57),Z6837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4444,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,(R Z5270 u106 106),Z902,Z902⟩,⟨(R u65 Z1692 65),(R (R Z5706 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 Z2875 119)⟩,⟨⟨(R u7 Z305 7),(R Z4931 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1056,Z5383,Z1056,Z1056⟩,⟨(R u71 Z2007 71),(R Z5868 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u119 Z3257 119)⟩,⟨⟨(R u76 Z478 76),(R Z5017 u106 106),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1220,Z5490,Z1220,Z1220⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6370,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3609⟩,⟨⟨(R u7 Z713 7),Z5123,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5616 u106 106),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2623,Z7032,Z2623,Z2623⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z952,Z5316,Z952,Z952⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5750 u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z2920⟩,⟨⟨(R u71 Z331 71),(R (R Z4954 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5409,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2064,Z6010,Z2064,Z2064⟩,Z3382⟩,⟨⟨Z545,(R Z5044 u114 114),Z545,Z545⟩,⟨(R u57 Z1239 57),(R (R (R Z5522 u36 36) u100 100) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2407,Z6474,Z2407,Z2407⟩,Z3696⟩,⟨⟨(R u71 Z751 71),(R Z5150 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1499 u125 125),(R (R Z5641 u114 114) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2668,Z7432,Z2668,Z2668⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4604,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z980,Z5345,Z980,Z980⟩,⟨(R Z1893 u45 45),(R (R Z5776 u106 106) u114 114),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4979 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),Z5439,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z2137 46),Z6086,(R u46 Z2137 46),(R u46 Z2137 46)⟩,Z3489⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5076 u36 36) u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1322,(R Z5553 u114 114),Z1322,Z1322⟩,⟨Z2446,Z6646,Z2446,Z2446⟩,Z3803⟩,⟨⟨Z798,(R Z5190 u124 124),Z798,Z798⟩,⟨Z1588,(R (R (R Z5663 u36 36) u100 100) u106 106),Z1588,Z1588⟩,⟨(R (R Z2744 u54 54) u61 61),Z7628,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4336,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,Z5240,Z859,Z859⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5692 u36 36) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u119 Z2859 119)⟩,⟨⟨Z286,Z4912,Z286,Z286⟩,⟨(R Z1018 u92 92),Z5368,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1966,(R Z5839 u114 114),Z1966,Z1966⟩,(R Z3069 u124 124)⟩,⟨⟨(R u65 Z431 65),(R Z5002 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5467 u106 106) u114 114),Z1197,Z1197⟩,⟨Z2236,Z6294,Z2236,Z2236⟩,Z3566⟩,⟨⟨Z679,Z5101,Z679,Z679⟩,⟨(R Z1392 u92 92),(R Z5602 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4464 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u114 114),(R (R Z5275 u106 106) u124 124),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1700 65),(R Z5712 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2897⟩,⟨⟨(R u71 Z318 71),Z4937,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1064,Z5387,Z1064,Z1064⟩,⟨(R u71 Z2016 71),Z5958,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨Z493,Z5022,Z493,Z493⟩,⟨Z1224,(R Z5494 u114 114),Z1224,Z1224⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6386,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5128 u36 36) u100 100) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5621,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2642,Z7070,Z2642,Z2642⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4564 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z967,(R Z5321 u114 114),Z967,Z967⟩,⟨(R Z1788 u36 36),(R Z5757 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z335 7),Z4959,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z5415 u124 124),Z1103,Z1103⟩,⟨Z2076,Z6030,Z2076,Z2076⟩,Z3422⟩,⟨⟨(R u76 Z577 76),Z5050,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1268 121),(R (R Z5527 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2431 109),Z6506,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3722⟩,⟨⟨(R Z780 u12 12),(R (R Z5155 u106 106) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1560,(R Z5648 u124 124),Z1560,Z1560⟩,⟨Z2677,Z7484,Z2677,Z2677⟩,Z4130⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4650 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z985 28),(R Z5350 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1900,(R Z5780 u106 106),Z1900,Z1900⟩,Z3018⟩,⟨⟨(R u71 Z367 71),Z4984,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R (R Z5443 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,Z3503⟩,⟨⟨Z628,Z5081,Z628,Z628⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5570 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2463,Z6682,Z2463,Z2463⟩,Z3823⟩,⟨⟨(R u76 Z802 76),(R (R Z5196 u36 36) u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1592,(R (R (R Z5668 u36 36) u100 100) u106 106),Z1592,Z1592⟩,⟨(R u119 Z2761 119),Z7728,(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R (R Z4266 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4384 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R (R (R Z5248 u36 36) u100 100) u106 106),Z879,Z879⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z5697 u36 36) u100 100) u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R u119 Z2864 119)⟩,⟨⟨Z290,(R Z4919 u124 124),Z290,Z290⟩,⟨Z1023,(R Z5373 u106 106),Z1023,Z1023⟩,⟨(R Z1974 u110 110),(R Z5845 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z458,Z5008,Z458,Z458⟩,⟨Z1207,(R (R Z5471 u106 106) u124 124),Z1207,Z1207⟩,⟨Z2240,Z6330,Z2240,Z2240⟩,Z3582⟩,⟨⟨(R Z699 u94 94),Z5108,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1398 28),(R Z5606 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2556 u114 114),Z6934,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4486 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5296 u124 124),Z917,Z917⟩,⟨Z1706,(R Z5716 u106 106),Z1706,Z1706⟩,(R u119 Z2905 119)⟩,⟨⟨(R u71 Z322 71),(R Z4942 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1073,Z5398,Z1073,Z1073⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5974,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3352⟩,⟨⟨(R u76 Z520 76),Z5028,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1228,(R Z5504 u124 124),Z1228,Z1228⟩,⟨(R (R u109 Z2347 109) u125 125),Z6406,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3647⟩,⟨⟨(R u71 Z736 71),(R (R Z5133 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1484,(R Z5632 u114 114),Z1484,Z1484⟩,⟨Z2649,Z7261,Z2649,Z2649⟩,Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4572 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z5326,Z971,Z971⟩,⟨Z1805,(R (R Z5768 u106 106) u114 114),Z1805,Z1805⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z339 7),Z4965,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,(R Z5421 u106 106),Z1114,Z1114⟩,⟨(R Z2082 u100 100),Z6046,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3428⟩,⟨⟨(R u76 Z585 76),(R Z5056 u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1276 121),(R (R Z5531 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2435,Z6526,Z2435,Z2435⟩,Z3776⟩,⟨⟨Z787,Z5164,Z787,Z787⟩,⟨Z1574,(R (R (R Z5653 u36 36) u100 100) u106 106),Z1574,Z1574⟩,⟨Z2699,Z7510,Z2699,Z2699⟩,(R Z4152 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4686 u114 114) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z990 28),(R (R Z5354 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u109 Z1908 109),(R Z5785 u106 106),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u57 Z3022 57)⟩,⟨⟨Z386,(R Z4989 u124 124),Z386,Z386⟩,⟨(R u71 Z1161 71),(R (R (R Z5448 u36 36) u100 100) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2190,Z6146,Z2190,Z2190⟩,Z3521⟩,⟨⟨(R u109 Z635 109),(R Z5086 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u28 Z1346 28),(R Z5584 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2489,Z6760,Z2489,Z2489⟩,Z3829⟩,⟨⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1598,(R (R Z5673 u36 36) u100 100),Z1598,Z1598⟩,⟨(R u126 Z2807 126),Z7849,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4430 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z891,(R (R (R Z5256 u36 36) u100 100) u124 124),Z891,Z891⟩,⟨(R u1 Z1663 1),(R (R Z5702 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u119 Z2869 119)⟩,⟨⟨Z294,Z4924,Z294,Z294⟩,⟨Z1050,(R Z5378 u106 106),Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z5851,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R u76 Z467 76),(R Z5012 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1213,Z5476,Z1213,Z1213⟩,⟨Z2245,Z6350,Z2245,Z2245⟩,Z3589⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5117 u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1405 28),(R Z5612 u106 106),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2584 u58 58),Z6980,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4506 u36 36) u100 100) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,(R Z5310 u124 124),Z945,Z945⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5736 u124 124),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,(R u119 Z2911 119)⟩,⟨⟨(R u71 Z327 71),Z4949,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,Z5402,Z1077,Z1077⟩,⟨(R Z2053 u36 36),Z5994,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3359⟩,⟨⟨(R u76 Z526 76),(R Z5040 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1232,Z5514,Z1232,Z1232⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6442,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R Z5138 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5636 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u119 Z2658 119),Z7375,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4106⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4584 u106 106) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5340 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1815 u100 100),(R (R Z5772 u106 106) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z343 7),Z4972,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R Z5433 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2123 121),Z6070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3470⟩,⟨⟨(R u76 Z594 76),Z5066,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1288,(R Z5547 u106 106),Z1288,Z1288⟩,⟨(R u109 Z2440 109),Z6610,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3784⟩,⟨⟨Z794,(R (R Z5181 u114 114) u124 124),Z794,Z794⟩,⟨Z1583,(R (R Z5658 u36 36) u100 100),Z1583,Z1583⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z7562,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4730 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,(R (R Z5359 u36 36) u100 100),Z1002,Z1002⟩,⟨Z1924,(R Z5796 u114 114),Z1924,Z1924⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4993 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5452 u36 36) u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,Z3531⟩,⟨⟨Z652,Z5091,Z652,Z652⟩,⟨Z1378,(R (R Z5591 u36 36) u100 100),Z1378,Z1378⟩,⟨(R (R Z2504 u110 110) u128 128),Z6807,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3837⟩,⟨⟨(R u65 Z843 65),Z5218,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1603,(R (R Z5677 u36 36) u100 100),Z1603,Z1603⟩,(R Z2821 u114 114),(R Z4306 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27555 ok27555)
