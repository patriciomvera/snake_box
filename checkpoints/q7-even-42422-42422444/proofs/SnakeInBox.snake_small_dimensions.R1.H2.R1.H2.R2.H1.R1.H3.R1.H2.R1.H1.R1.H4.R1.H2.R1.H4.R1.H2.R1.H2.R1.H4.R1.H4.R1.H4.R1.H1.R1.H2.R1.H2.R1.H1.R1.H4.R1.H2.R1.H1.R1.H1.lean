import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277119) (lf 7453232287984164061210) (lf 90117)) (node (lf 1008894837821505680) (lf 125356540198966) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1144019321196298414) (lf 98962892193844) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 87968782729248) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 756683911430455428) (lf 3359079) (lf 8781505953182282924068) (lf 756683911430455428)) (node (lf 26940786663461) (lf 131957099724906) (lf 26940786663461) (lf 26940786663461)) (node (lf 963883583311200390) (lf 8412679167994082541622) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1071985919098699946) (lf 6494001586253917896712) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715085) (lf 14630469639) (lf 7969885249331675054128) (lf 10805715085)) (node (lf 4228243499) (lf 8412697168098940895260) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 981901273039798344) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 7674539165976971395084) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 92369446043676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12148056213) (lf 7822257251347178405932) (lf 12148056213) (lf 12148056213)) (node (lf 52232775721031) (lf 9371999948313946046548) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7305703368091958116372) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3457353) (lf 7453223284083444187168) (lf 1204359)) (node (lf 8338730055520019054755) (lf 14227767368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 963869283149594676) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 972886379015635014) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017453136196747268) (lf 3441009) (lf 7969786164642314584102) (lf 81000834017453136196747268)) (node (lf 11879653541) (lf 8633850931400998748188) (lf 11879653541) (lf 11879653541)) (node (lf 58829979623499) (lf 1053942375477198902) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 7969786148149640167432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10134659219) (lf 963862688294420520) (lf 7674737351848366751806) (lf 10134659219)) (node (lf 1450033) (lf 774711499716657192) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 119853613269064) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023607) (lf 7969759128750899150860) (lf 2023607) (lf 2023607))) (node (node (lf 18143888236557) (lf 94569274638376) (lf 18143888236557) (lf 18143888236557)) (node (lf 855784546461073558) (lf 8633995055385167888428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108004270019068102) (lf 8412724223781565628506) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3195163) (lf 7969930269934786052116) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 8781505950983259668512) (lf 4630618117)) (node (lf 99517413531813) (lf 117661971955796) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 1144013269855158324) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 7010429355525432049672) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 3416479) (lf 7969903258232626429990) (lf 385031)) (node (lf 129205167022243) (lf 8412535038512355262492) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 8855355991966666555450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1144046262788374702) (lf 7969885227341442498568) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626131) (lf 954862086109429812) (lf 7674755369545411149892) (lf 99516339626131)) (node (lf 797232803100295312) (lf 954855485617012776) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107603027) (lf 1080992560946430024) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529086) (lf 7453160227091591118868) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 720662262378037388) (lf 100067101294636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11585104751532957843482) (lf 8634058105779951190060) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 1144037459110969440) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 7453277321781414592534) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3244383) (lf 7453232293481722200100) (lf 188423)) (node (lf 56628540153895) (lf 125358956118106) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276964839556) (lf 100062403821622) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227))) (node (node (lf 1433759) (lf 11275395112) (lf 7674755355251759988778) (lf 1433759)) (node (lf 11068532859376786243596) (lf 7822338307344378200092) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114362968260748) (lf 1026922976467779642) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507124760752) (lf 7231790286609372577804) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985488019) (lf 112155286896651) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170915) (lf 8634103139577201721384) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 9371999943915899535436) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 7305631310497920057364) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 112162266251316) (lf 10671579287) (lf 10671579287)) (node (lf 102266662387868) (lf 819754093060210740) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332690001999) (lf 666609718919331852) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522861) (lf 909809594409762838) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 7453340374375221149722) (lf 155659)) (node (lf 2617548835) (lf 139650191573046) (lf 2617548835) (lf 2617548835)) (node (lf 9371806279240076607646) (lf 8412634130898297126964) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12986944728738332016672) (lf 909820591069544490) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 221195) (lf 3359083) (lf 882795693226885156) (lf 221195)) (node (lf 26940786663433) (lf 6715371533333206204444) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852103) (lf 9371909859828724056118) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 7674593206973476683784) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456905) (lf 15301959780) (lf 909823888060923952) (lf 11879456905)) (node (lf 7449600047) (lf 8634085118581622439964) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1053958868151468104) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 6493974566855176880140) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407060603027) (lf 102265050841116) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405351) (lf 918828887084433452) (lf 3691405351) (lf 3691405351)) (node (lf 65427317907527) (lf 8855419057754612645974) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 7453340371076686266388) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3244363) (lf 6494019613846566944800) (lf 1597579)) (node (lf 55528357437477) (lf 15301640264) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 8412697181293080428596) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 5460866824533992112136) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 3359091) (lf 7453340380972290916390) (lf 112710479093893)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 9372026953419035902006) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 7453340364479616499720) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 1080956278606266408) (lf 7674755366246876266558) (lf 10403111059)) (node (lf 3288703017) (lf 7822230227550390878248) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353741) (lf 1026943867054456904) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023641) (lf 7453340366678639755276) (lf 2023641) (lf 2023641))) (node (node (lf 1279039888305635340) (lf 11274879016) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1107989974220062870) (lf 8412670155297269645356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108004270018969750) (lf 8634103167064992415834) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326235) (lf 7305631311597431685142) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 8781532972581023940640) (lf 9463472261)) (node (lf 125906229469349) (lf 14227914836) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 7822257256844736544822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780423) (lf 7674512142180183867400) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81605370723245044590002182) (lf 3539325) (lf 7453277332776530870314) (lf 81605370723245044590002182)) (node (lf 8633913990596238000266) (lf 9371765730346996776988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 42336231399437) (lf 954865382429720634) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696787118) (lf 8781559980984648679432) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136283269) (lf 98965107032116) (lf 7674755370644922777670) (lf 117110136283269)) (node (lf 1080961229026295952) (lf 1026913080728682536) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586627) (lf 8412670172889455689804) (lf 6107586627) (lf 6107586627)) (node (lf 140204243271870) (lf 6272586620770541846548) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (node (lf 12550824091) (lf 1008900881376870444) (lf 12550824091) (lf 12550824091)) (node (lf 12765696389844703002650) (lf 1053967664244637796) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211559) (lf 7453340372176197894166) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3375457) (lf 7969759141945038684196) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 125359358771296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 7822338321638029361206) (lf 56630687899719) (lf 56630687899719)) (node (lf 58830516477995) (lf 7674566185375712411656) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 12080701492) (lf 7231979457584931782704) (lf 1187857)) (node (lf 11611234445) (lf 8633995046589074866204) (lf 11611234445) (lf 11611234445)) (node (lf 5436465227) (lf 1053944574500454458) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 963857191810515078) (lf 125351037042695) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12282388627) (lf 8412526040109193527340) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 981901273845153876) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3211529) (lf 6493992585651732906004) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 819754095073476660) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938767) (lf 891794098334777364) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 6125039693076896153626) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 7453376403172240179226) (lf 548883)) (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (node (lf 401441) (lf 7896161325630509187124) (lf 401441) (lf 401441)) (node (lf 15101264032) (lf 882809988421550142) (lf 15101264032) (lf 15101264032))) (node (node (lf 1269899) (lf 3162479) (lf 909817290991157284) (lf 1269899)) (node (lf 2751766537) (lf 8043537106642709839900) (lf 2751766537) (lf 2751766537)) (node (lf 44535120437257) (lf 1008906378935009334) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 7231889363602151653384) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 16107266160) (lf 972874282844225584) (lf 14027202705)) (node (lf 16040468655) (lf 9371972895929856196636) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 1008923970718318664) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 7453205258689818394636) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (node (lf 7986405415) (lf 1026915279751938092) (lf 7986405415) (lf 7986405415)) (node (lf 103367511405016791359471638) (lf 8855446079352376918102) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 7453367392674450538516) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7969786161343779700768) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 17046683720) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 8634085131775761973300) (lf 15235375299) (lf 15235375299)) (node (lf 59930162274341) (lf 6272523563778688778248) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046286980976582794) (lf 3506547) (lf 7453367402570055188518) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 810733701679185948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 981886979388538938) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203907735787) (lf 8781505937789120135176) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 94567328710700) (lf 936853182406590526) (lf 14161240211)) (node (lf 3288670225) (lf 6863008542915004121128) (lf 3288670225) (lf 3288670225)) (node (lf 1080987069898670284) (lf 1144037459110920264) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007707) (lf 7453376395475658784780) (lf 1007707) (lf 1007707))) (node (node (lf 88521223397517) (lf 119858042454056) (lf 88521223397517) (lf 88521223397517)) (node (lf 434217) (lf 9371900847131911159852) (lf 434217) (lf 434217)) (node (lf 48934106603593) (lf 9371999951612480929882) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490077) (lf 7010510428015306260502) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 8781541979780278698016) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 119861129461846) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 837769593094619190) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219110) (lf 7305586267904576503816) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 3441023) (lf 7969849217236121141290) (lf 1433745)) (node (lf 26941055131661) (lf 918820090991411228) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124496039062568972) (lf 9371909862027747311674) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662171728) (lf 5534689831825006821388) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 954862087049461892) (lf 963870384875814966) (lf 972886377472131142) (lf 954862087049461892)) (node (lf 3959857203) (lf 7822338313941447966760) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 8412724216084984234060) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7453178241490100633620) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 125355869110316) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1026915279886385196) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698561690) (lf 9371999957110039068772) (lf 14698561690) (lf 14698561690)) (node (lf 3326247) (lf 7305793441184017317910) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 7674638258362913259556) (lf 9740061023700435124228)) (node (lf 100616656707747) (lf 139653010145376) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217785703672605851654) (lf 7896161326730020814902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 6493992579054663139336) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957261) (lf 12483354682) (lf 855780692532379696) (lf 5435957261)) (node (lf 11611185293) (lf 8043735265026314502172) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 954875276826345544) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 7453160222693544607756) (lf 1007699) (lf 1007699))) (node (node (lf 1269787) (lf 1026932874555457612) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 6863008545114027376684) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1026937270118940756) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 7674584206371291693076) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 131953475846196) (lf 6509830173) (lf 6509830173)) (node (lf 96114251522628260181950494) (lf 8043618184630142189620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418591) (lf 855771897982861344) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359035) (lf 7231844337501482516506) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 909811793433018394) (lf 1138821)) (node (lf 12013854883) (lf 128655343566906) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 8634031088580233429044) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 972881980969123902) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3309935) (lf 7231916401692590342182) (lf 42334217805837)) (node (lf 97318121824393) (lf 7527046286976412385308) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101460469257547055112) (lf 1026920777444524086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129856929895) (lf 7231916385199915925512) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1053928081825431563) (lf 7969876249829001691198) (lf 1812111379)) (node (lf 12819226791) (lf 9371999917527620468764) (lf 12819226791) (lf 12819226791)) (node (lf 62127843385361) (lf 1080981565829988424) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986798679) (lf 7453232280287582666764) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618171440365453450) (lf 10469818396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015642742935) (lf 1144008871808401452) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 8855464093750886432854) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 7674737328758622568468) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 7453340377673756033056) (lf 2483101701)) (node (lf 99517145063587) (lf 125358016593996) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412128323) (lf 8855464075059188760628) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 7674476113383164837896) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385041) (lf 3187075) (lf 7674737338654227218470) (lf 385041)) (node (lf 90068884532267569981440010) (lf 819740898920677404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 1144016568389795898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203907735727) (lf 7969876220142187741192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 1053936880133685292) (lf 7674737355146901635140) (lf 46732801187861)) (node (lf 97318524526761) (lf 9371765736944066543656) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898670224) (lf 1144039658134208584) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2089087) (lf 909804096851623948) (lf 2089087) (lf 2089087))) (node (node (lf 88521223348365) (lf 128654135607336) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 9371909854331165917228) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 8855464099248444571744) (lf 14564384981) (lf 14564384981)) (node (lf 3211553) (lf 7969741119849947774998) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 8781559994178788212768) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 128657222615126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 963870381587365942) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175112361) (lf 5903651732698609958920) (lf 16175112361) (lf 16175112361))) (node (node (lf 1695883) (lf 9060286475) (lf 7674728333653995716650) (lf 1695883)) (node (lf 59926403964941) (lf 1026906483658915868) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 9371927876426256826426) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194321) (lf 6124985642184786214924) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256632915856606773254) (lf 102263910105146) (lf 972891875030270032) (lf 10256632915856606773254)) (node (lf 3959840803) (lf 8634031081983163662376) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 9371972922318135263308) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 6272613642368306118676) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614550798358) (lf 139649520484396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1532061) (lf 1053936877919060012) (lf 1532061) (lf 1532061)) (node (lf 53332690034775) (lf 855758703843328008) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 7674737329858134196246) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205152083120300038) (lf 3424613) (lf 7305766427282834440228) (lf 9740205152083120300038)) (node (lf 819747502366670982) (lf 139653278580836) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 963883583311200390) (lf 8634031089679745056822) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130857656139978) (lf 7453223270889304653832) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 3288604689) (lf 13691347020) (lf 7674728336952530599984) (lf 3288604689)) (node (lf 3288719399) (lf 8855392004271011168284) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 112157031759944) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987))) (node (node (lf 50031738740763) (lf 1144031961552699403) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363716796102272647188) (lf 819749697026965548) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 118761551708308) (lf 1053958868151615572) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260685) (lf 7305676346494193844244) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938193) (lf 116560447045686) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866527) (lf 963869282075738164) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658223678075989245982) (lf 909815093511405600) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506491) (lf 720660609083113498) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 7305676349792728727578) (lf 155653)) (node (lf 123156108132496) (lf 12214648886) (lf 123156108132496) (lf 123156108132496)) (node (lf 1144019321196298398) (lf 1053941275965325364) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332287299617) (lf 909818392046288934) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 92368171745412) (lf 3408231) (lf 7305793448880598712356) (lf 92368171745412)) (node (lf 2751782949) (lf 139653681234026) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 963870382661222454) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194667) (lf 7231871349203642138632) (lf 7584194667) (lf 7584194667))) (node (node (lf 11879456909) (lf 14630469643) (lf 891809489551409200) (lf 11879456909)) (node (lf 7449468971) (lf 8634058096983858167836) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 1008922871206674504) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 6051252709085342334988) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957988797898440714) (lf 94568469331996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 99517749035156) (lf 8412553061706957799468) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232775720983) (lf 9372026969911710318676) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7453277320681902964756) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597575) (lf 3490121) (lf 6494001599448057430048) (lf 1597575)) (node (lf 1351717) (lf 14362001480) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 8634040095779488186420) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 972886379418288198) (lf 15369789635) (lf 15369789635))) (node (node (lf 112709673787525) (lf 3457393) (lf 792724800190939174) (lf 112709673787525)) (node (lf 11342749833) (lf 8855211860285916020764) (lf 11342749833) (lf 11342749833)) (node (lf 58829979639883) (lf 1080963973644075062) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 792708307516522504) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 1026913083346157608) (lf 7969885257028256448574) (lf 10403094675)) (node (lf 3288719405) (lf 8412490009113151242280) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461298454544) (lf 1053962166686400584) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783959) (lf 7453277316283856453644) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 98967321215016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974220161190) (lf 8855355984270085161004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 972895731106496662) (lf 1008926170144309338) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244315) (lf 972858889681436692) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 7305793446681575456800) (lf 2483200005)) (node (lf 95119098552453) (lf 119860995244116) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 9371999930721760002100) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 7231790284410349322248) (lf 15369543845) (lf 15369543845))) (node (node (lf 385055) (lf 3441021) (lf 909818390502785062) (lf 385055)) (node (lf 6862972516324592599178) (lf 819740900933943324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 9371864826031473524794) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 891787499318853640) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117108525670547) (lf 963869285364187188) (lf 7969930296323065118788) (lf 117108525670547)) (node (lf 1080961229026328744) (lf 963862685005971496) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5704933443) (lf 1144042956669141064) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902398014) (lf 5903651739295679725588) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 102266124582956) (lf 1302559) (lf 1302559)) (node (lf 11585104749883086422042) (lf 8855419034664868462636) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905947) (lf 8855491120846208843872) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227941) (lf 792716004097916950) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3277151) (lf 7674593222366639472676) (lf 319495)) (node (lf 56628540203047) (lf 14630568026) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1053942375476953142) (lf 1630279) (lf 1630279)) (node (lf 61030211084363) (lf 7231844327605877866504) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1695903) (lf 11274616843) (lf 7969903260431649685546) (lf 1695903)) (node (lf 97318390292645) (lf 8265060165114212745244) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713499443340) (lf 8634103149472806371386) (lf 112713499443340) (lf 112713499443340)) (node (lf 974965) (lf 7305577262904345001996) (lf 974965) (lf 974965))) (node (node (lf 118209782145171) (lf 112159514787912) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 9371972902526925963304) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 9372026965513663807564) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7453205263087864905748) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 116560312827956) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 7822239241346715402292) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 855760903269236748) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178801) (lf 8781559988681230073878) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 7969849208440028119066) (lf 286731)) (node (lf 2885984291) (lf 12482838586) (lf 2885984291) (lf 2885984291)) (node (lf 516145) (lf 918833286875807796) (lf 516145) (lf 516145)) (node (lf 1585320401054597152) (lf 909820591472197674) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 3391851) (lf 7453376408669798318116) (lf 352267)) (node (lf 2751782921) (lf 6862945485923151052828) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453641) (lf 8634058111277509328950) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194661) (lf 7969741112153366380552) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940553) (lf 1106022) (lf 8781560002974881234992) (lf 14026940553)) (node (lf 11879702699) (lf 1026906483793362972) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412365) (lf 1080980466318344264) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 7010483400919983849484) (lf 958565) (lf 958565))) (node (node (lf 120409073885339) (lf 10469572636) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309031) (lf 954857684640268332) (lf 4228309031) (lf 4228309031)) (node (lf 52232641372183) (lf 9371927891819419615318) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522835) (lf 7969849205141493235732) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335443) (lf 3260747) (lf 7453250305681208459296) (lf 1335443)) (node (lf 55528894308389) (lf 835656) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 8634058110177997701172) (lf 14161600707) (lf 14161600707)) (node (lf 1053967672365564066) (lf 5682227753418909384712) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 6346382602072256233604) (lf 3391859) (lf 7969849215037097885734) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 7822230220953321111580) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 918836583665827898) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 7674701293364533772296) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 1144006673389568040) (lf 909831584642318398) (lf 12013723795)) (node (lf 62125695672361) (lf 7896017203845363302440) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556881) (lf 123152148201544) (lf 123709085556881) (lf 123709085556881)) (node (lf 2015448) (lf 7969849200743446724620) (lf 2015448) (lf 2015448))) (node (node (lf 1279038238836817932) (lf 112161460944936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 954857685848326188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 8855464095949909688410) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 7453205264187376533526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 7453376406470775062560) (lf 10000343173)) (node (lf 125905424130181) (lf 128657088397396) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289283) (lf 7896044233139708969014) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 6493929528659879837704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 3359103) (lf 7969786166841337839658) (lf 1187979)) (node (lf 8633913991695749628042) (lf 837755297430192156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 8855392020763685584954) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 7969930263337716285448) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 1053941275965161483) (lf 909835982688829510) (lf 810733704834072708)) (node (lf 1080961228892078224) (lf 92365822427176) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430150867) (lf 954875278034370636) (lf 14430150867) (lf 14430150867)) (node (lf 17114775742) (lf 7010456383720266088468) (lf 17114775742) (lf 17114775742))) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (node (lf 12550758555) (lf 8634085127377715462188) (lf 12550758555) (lf 12550758555)) (node (lf 12765696388194831515674) (lf 1080989262411513956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227943) (lf 7969849206241004863510) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3408225) (lf 7231916400593078714404) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 15033221216) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151012419) (lf 8412634131997808754742) (lf 56630151012419) (lf 56630151012419)) (node (lf 109412288176133265261609034) (lf 8781370829800298774536) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1140957193) (lf 12080734260) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 11879686309) (lf 8855355975473992138780) (lf 11879686309) (lf 11879686309)) (node (lf 5436465223) (lf 1144016568390041658) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 666609716973174796) (lf 974931) (lf 974931))) (node (node (lf 963870385950048390) (lf 128652189450312) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550824099) (lf 810742497772208172) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 8855419056655101018196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 7231862348601457147924) (lf 3227913) (lf 3227913))) (node (node (lf 6509830175) (lf 125356405981236) (lf 6509830175) (lf 6509830175)) (node (lf 8523341883) (lf 8633895980591412068404) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 720660610626617370) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 8781541976481743814682) (lf 548899)) (node (lf 12013838499) (lf 123157785346106) (lf 12013838499) (lf 12013838499)) (node (lf 175926021586976) (lf 8265096207105371308084) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101198496) (lf 909831586185822270) (lf 15101198496) (lf 15101198496))) (node (node (lf 1400971) (lf 3244399) (lf 8781559996377811468324) (lf 1400971)) (node (lf 3288670217) (lf 8412471988117571960860) (lf 3288670217) (lf 3288670217)) (node (lf 48933166948361) (lf 8634085132875273601078) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 7453250292487068925960) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252833928) (lf 17046757502) (lf 7305793463174249873470) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1053928081826037788) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 1026938369496236104) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800679) (lf 7674566187574735667212) (lf 8523800679) (lf 8523800679))) (node (node (lf 6862900449933387776138) (lf 119857237147676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638307581975) (lf 94564845682732) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 9371954913417183887446) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293461) (lf 7674728321559367811092) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3457357) (lf 792721501656055840) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 116561923440716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 9371954894725486215220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382426180) (lf 6493884492663606050824) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7527046286980775231620) (lf 3539315) (lf 7674728331454972461094) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 8633886960198017777692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1026922976333332538) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090831) (lf 7305793433487435923464) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 918828891312324652) (lf 8781587032269226901566) (lf 7748434236364146507923)) (node (lf 7583703081) (lf 819747495990444072) (lf 7583703081) (lf 7583703081)) (node (lf 1008921229322190992) (lf 125351171489864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 7674737324360576057356) (lf 1007675) (lf 1007675))) (node (node (lf 10805813403) (lf 123156577386536) (lf 10805813403) (lf 10805813403)) (node (lf 171527438237736) (lf 8412679162496524402732) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332287348809) (lf 9372026973210245202010) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522845) (lf 7231871356900223533078) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 7674755349754201849888) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 8633913996089433210934) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 7453160220494521352200) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 3473791) (lf 855777393997496362) (lf 1695889)) (node (lf 59926672416811) (lf 954848888547246108) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124497688531337228) (lf 8412697184591615311930) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1657386792662171696) (lf 5682263784414951669772) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7822230220957683957892) (lf 100064618659894) (lf 8781623065464292442182) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 8412634124301227360296) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1026932872072429644) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 7674539170375017906196) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 11543560236) (lf 4228112407) (lf 4228112407)) (node (lf 855786745484361882) (lf 8634103141776224976940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698496154) (lf 9372026978707803340900) (lf 14698496154) (lf 14698496154)) (node (lf 3162411) (lf 7453367393773962166294) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7969786163542802956324) (lf 9740205138888510980100)) (node (lf 100617059377319) (lf 15301656676) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768226848774) (lf 8265096208204882935862) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 7010501413119470108680) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731785) (lf 12483387450) (lf 8781505959779352690736) (lf 2214731785)) (node (lf 792728653582860428) (lf 8412670146501176623132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 963882476215304264) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 6051225687487578062860) (lf 1007667) (lf 1007667))) (node (node (lf 32437673631771) (lf 1053954472319729740) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187621) (lf 819749695013699628) (lf 3557187621) (lf 3557187621)) (node (lf 117112149942421) (lf 8634103163766457532500) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 738671709057744916) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 139650057355316) (lf 6509830161) (lf 6509830161)) (node (lf 105015911309471) (lf 8412553066105004310580) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 855771898385514528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 7305631313796454940698) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 6125057710773940551712) (lf 1204357)) (node (lf 15235080355) (lf 131953878499386) (lf 15235080355) (lf 15235080355)) (node (lf 5033746499) (lf 8855392017465150701620) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 936856482484977732) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 7305703377987562766374) (lf 80999653353768227677749252)) (node (lf 11879653543) (lf 7822194192156302082076) (lf 11879653543) (lf 11879653543)) (node (lf 12101460473106039095304) (lf 8634103147273783115830) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826572574827) (lf 7305703361494888349704) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 810740301231980584) (lf 882809986878046270) (lf 1812127763)) (node (lf 16040452263) (lf 9372026939125384740892) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 1144031961552699464) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 7305676342096147333132) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539877081226) (lf 128653330300956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322663) (lf 7822338316140471222316) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 9371972927815693402198) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 8781541973183208931348) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 7674701306558673305632) (lf 4630585349)) (node (lf 125905424130211) (lf 13691043916) (lf 125905424130211) (lf 125905424130211)) (node (lf 55531042021443) (lf 9371972909123995729972) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382180388) (lf 5682263782215928414216) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 647185) (lf 3219847) (lf 7969885243834116915238) (lf 647185)) (node (lf 129204227498147) (lf 7527091322972686172188) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 7822338323837052616762) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203773485263) (lf 882780300064096264) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182836931262867980292) (lf 837768495797583924) (lf 7969885260326791331908) (lf 10182836931262867980292)) (node (lf 97318390276241) (lf 837761894499958824) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898653840) (lf 128649974825032) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826975227999) (lf 8781559983183671934988) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (node (lf 32439015923739) (lf 8265123224305089069100) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272279) (lf 9371972933313251541088) (lf 15101272279) (lf 15101272279)) (node (lf 3244321) (lf 7453250300183650320406) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 8781587015776552484896) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 131955757547606) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 954875284410613892) (lf 981884780365283382) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876137) (lf 7453178234893030866952) (lf 1876137) (lf 1876137))) (node (node (lf 1302663) (lf 10469212167) (lf 7453376411968333201450) (lf 1302663)) (node (lf 26941055082509) (lf 85768752660508) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8412724206189379584058) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194289) (lf 6272559594774731063308) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777031044682629126) (lf 981886982677020730) (lf 1071971067906211920) (lf 10256777031044682629126)) (node (lf 3959840787) (lf 963862686079828008) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1053954470105104460) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 6493974571253223391252) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (node (lf 1482925) (lf 1080958476085936172) (lf 1482925) (lf 1482925)) (node (lf 53332690034767) (lf 909801899371872264) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 7969885235038023893014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454789) (lf 3457381) (lf 7453340379872779288612) (lf 92918464454789)) (node (lf 819750800968704134) (lf 15704342630) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113263053914246) (lf 8855392018564662329398) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857656139946) (lf 7674584199774221926408) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436088337) (lf 14228185172) (lf 7969876242132420296752) (lf 5436088337)) (node (lf 4228259887) (lf 9371900838335818137628) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1053954470104891464) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 7231817308207136849932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738707987) (lf 1053962166686400523) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170917) (lf 8633895976193365557292) (lf 12148170917) (lf 12148170917)) (node (lf 117112082825364) (lf 1080980466318491732) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453))) (node (node (lf 88521290514576) (lf 117659958689846) (lf 88521290514576) (lf 88521290514576)) (node (lf 140200551833775) (lf 981883680853655604) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 909815093914058784) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 6272631660065350516762) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7453250302382673575962) (lf 286725)) (node (lf 123156108116112) (lf 128655075131446) (lf 123156108116112) (lf 123156108116112)) (node (lf 1144019321196232862) (lf 1080962874132201524) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315920) (lf 909818392448942118) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92368641532038) (lf 3424615) (lf 7453367401470543560740) (lf 92368641532038)) (node (lf 22542605918217) (lf 139654083887216) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 8634040096878999814198) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 7305658325498614562824) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940557) (lf 15033491552) (lf 7674755358550294872112) (lf 14026940557)) (node (lf 4228243495) (lf 8855419025868775440412) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1026937269984591944) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 6125039685380314759180) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 98966515908636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 8855274919476792344620) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8412697199984778100822) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7231979442191768993812) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3162443) (lf 7305658338692754096160) (lf 1204363)) (node (lf 55528894275619) (lf 14630469704) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 8855401024664405458996) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 972891876573773904) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3482023) (lf 7231979452087373643814) (lf 112710479126669)) (node (lf 11879653513) (lf 9371720694350722990108) (lf 11879653513) (lf 11879653513)) (node (lf 99739700883462732043010058) (lf 1144014369366786102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 7231979435594699227144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 92368037265448) (lf 891817186132803646) (lf 12013707411)) (node (lf 3288719401) (lf 8633850937998068514856) (lf 3288719401) (lf 3288719401)) (node (lf 123709085573325) (lf 1080983764853276744) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783927) (lf 7969786150348663422988) (lf 17114783927) (lf 17114783927))) (node (node (lf 18143888187405) (lf 100066832859176) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161174) (lf 9371864818334892130348) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108004270019068054) (lf 8855446081551400173658) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3277083) (lf 5903651740395191353366) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 7453367399271520305184) (lf 4630683653)) (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042021381) (lf 9372026952319524274228) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909249589412) (lf 7305577260705321746440) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647199) (lf 3473789) (lf 8781559997477323096102) (lf 647199)) (node (lf 8633859947400709554314) (lf 8633895967397272535068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 8043735281518988918842) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762365821102) (lf 7674755336560062316552) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136283283) (lf 1026919680147488820) (lf 936856480941473860) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 981877083783888936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5704933395) (lf 1144046255204073544) (lf 5704933395) (lf 5704933395)) (node (lf 140204310388927) (lf 6051225691885624573972) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846491) (lf 11543314476) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 9371927868729675431980) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 9371999954911015813216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 7231979443291280621590) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3318163) (lf 7969741127546529169444) (lf 581639)) (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56629748359235) (lf 1080963973643829302) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 7305631303900850290696) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 11275427880) (lf 909820589526040618) (lf 1695919)) (node (lf 11879686315) (lf 8412634117704157593628) (lf 11879686315) (lf 11879686315)) (node (lf 114362968211596) (lf 8855464078357723643962) (lf 114362968211596) (lf 114362968211596)) (node (lf 958563) (lf 7453151215494289850380) (lf 958563) (lf 958563))) (node (node (lf 118209782210711) (lf 117653516124167) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 810742495758942252) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486623812) (lf 8855401042256591503444) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3482023) (lf 7674566191972782178324) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 117659824472116) (lf 12819095703) (lf 12819095703)) (node (lf 4228341815) (lf 8264961099116549947444) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001951) (lf 909804098395127820) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211569) (lf 936831192174034966) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3457347) (lf 855768597904474138) (lf 548875)) (node (lf 2886000675) (lf 116560715481146) (lf 2886000675) (lf 2886000675)) (node (lf 516129) (lf 8633995059783214399540) (lf 516129) (lf 516129)) (node (lf 123709622460577) (lf 909823889604427824) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 614411) (lf 3441003) (lf 891802892481642532) (lf 614411)) (node (lf 3288670245) (lf 756690504137375772) (lf 3288670245) (lf 3288670245)) (node (lf 48933166964745) (lf 9371927874227233570870) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194637) (lf 747672311242735624) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 15704612970) (lf 7969930285327948841008) (lf 11879587985)) (node (lf 11879702695) (lf 8634103132980131954716) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1144030862041055304) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 7231844329804901122060) (lf 958549) (lf 958549))) (node (node (lf 120407194820755) (lf 112160655638556) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309015) (lf 963864884029227052) (lf 4228309015) (lf 4228309015)) (node (lf 103367511432038939215151174) (lf 8412724221582542372950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 855765299369590804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3342667) (lf 7305703374689027883040) (lf 1597587)) (node (lf 55528894341157) (lf 15704342600) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 8412724202890844700724) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 5903588682303826657288) (lf 1876069) (lf 1876069))) (node (node (lf 7526974222789667537028) (lf 3424627) (lf 8781505954281794551846) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 8043591149838238384156) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 954865381221662778) (lf 120410416455883) (lf 120410416455883)) (node (lf 110621361578709332567638062) (lf 7969849198544423469064) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161207443) (lf 94562832187399) (lf 8781560010671462629438) (lf 14161207443)) (node (lf 3288702993) (lf 8633886966795087544360) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579089) (lf 1053965465221333064) (lf 132505178579089) (lf 132505178579089)) (node (lf 1040507) (lf 855760901323079692) (lf 1040507) (lf 1040507))) (node (node (lf 1279039888305586188) (lf 116559507521576) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 450613) (lf 8634031084182186917932) (lf 450613) (lf 450613)) (node (lf 1777753) (lf 9371972930014716657754) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 7231862349700968775702) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 7674737335355692335136) (lf 11074084997)) (node (lf 125905692565637) (lf 131955623329876) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 8043618185729653817398) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 7010438362724686807048) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187975) (lf 3383707) (lf 7231979454286396899370) (lf 1187975)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 9371900854828492554298) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856716849) (lf 936823495592640520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954848892909928580) (lf 1080962875676033076) (lf 7969930297422576746566) (lf 954848892909928580)) (node (lf 1466419) (lf 1053934678895558696) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 8634031101774372962380) (lf 14698586323) (lf 14698586323)) (node (lf 17114710206) (lf 7231817312605183361044) (lf 17114710206) (lf 17114710206))) (node (node (lf 2080595991) (lf 119858310889516) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 8855446056262632734764) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 1144039658134224996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 855766398881218582) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3440993) (lf 7305703376888051138596) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 128657893703776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 8633995060882726027318) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133265261609002) (lf 6125057697579801018376) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 2214731789) (lf 12214919222) (lf 7453340386469849055280) (lf 2214731789)) (node (lf 97318390243469) (lf 9371864809538799108124) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 8855491099955487916090) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 963870386419851398) (lf 131948912115719) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550824083) (lf 8633886968994110799916) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486509076) (lf 8412724220483030745172) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 7305649324896429572116) (lf 3260681) (lf 3260681))) (node (node (lf 2214830097) (lf 12080431156) (lf 2214830097) (lf 2214830097)) (node (lf 8523341879) (lf 8855256909476329340980) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 909811794976522266) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 6493974574551758274586) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 7674755346455666966554) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8412670159695316156468) (lf 1597507) (lf 1597507)) (node (lf 123709555343520) (lf 909831586588475454) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1663115) (lf 3260783) (lf 7453250308979743342630) (lf 1663115)) (node (lf 97318121824421) (lf 8633832917002489233436) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933703852041) (lf 8855446061760190873654) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 7674611221371986198536) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 85766739034123) (lf 7453367415764194721854) (lf 1204243)) (node (lf 12819226795) (lf 1144000075715624988) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 117654589980744) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 7453223273088327909388) (lf 8523800663) (lf 8523800663))) (node (node (lf 8043492070650799079562) (lf 123155772080156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642841255) (lf 1053936877918814252) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748119) (lf 1026938369630568534) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 882786897133862932) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3490125) (lf 7231979448788838760480) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 117661435084876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1026919677932896308) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382426148) (lf 7231754255613330292744) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 139275) (lf 3252619) (lf 7969876236634862157862) (lf 139275)) (node (lf 90068884532267570048622602) (lf 9371756723147742019612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 102261427077178) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090799) (lf 7453367386077380771848) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 1026915282369413164) (lf 972881979425620030) (lf 1220629)) (node (lf 7583703057) (lf 7822239234749645635624) (lf 7583703057) (lf 7583703057)) (node (lf 1080978823360118928) (lf 1053967664244621384) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007725) (lf 7674755338759085572108) (lf 1007725) (lf 1007725))) (node (node (lf 10537361557) (lf 125355600674856) (lf 10537361557) (lf 10537361557)) (node (lf 1531963) (lf 963864885103083564) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 1026943867188707424) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522847) (lf 7305658333195195957270) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 7969903254934091546656) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 8855274924974350483510) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012120989734) (lf 7674521149379438624776) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1302667) (lf 3506559) (lf 8781505956480817807402) (lf 1302667)) (node (lf 24741897609229) (lf 963856087936204828) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8634058113476532584506) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 5903624713299868942348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954862087519248516) (lf 1080963975187660854) (lf 1071965570348073030) (lf 954862087519248516)) (node (lf 3557187603) (lf 8265096200508301541416) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 8634103159368411021388) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 6051252713483388846100) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 128654404042796) (lf 6375596055) (lf 6375596055)) (node (lf 1532085) (lf 8855464070661142249516) (lf 1532085) (lf 1532085)) (node (lf 120410617757850) (lf 1080992560946430054) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 7674728322658879438870) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3375461) (lf 792723700679311396) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 128658162139236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768159698950) (lf 8412670160794827784246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7231862342004387381256) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473609) (lf 1105992) (lf 7305793455477668479024) (lf 3288473609)) (node (lf 1433647) (lf 954848889755303964) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 981896874993221704) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 6125012663782550487052) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 1053958868151468043) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187605) (lf 7822239236948668891180) (lf 3557187605) (lf 3557187605)) (node (lf 119311307415701) (lf 8855464092651374805076) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884652048) (lf 102266795671606) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 918833285130944564) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658228184424664121374) (lf 891800695001890848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 7453205266386399789082) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 6493992592248802672672) (lf 1335429)) (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 9371900851529957670964) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 936856482887630916) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3375473) (lf 7453277330577507614758) (lf 81000833945388945089052676)) (node (lf 11342766217) (lf 8412490002516081475612) (lf 11342766217) (lf 11342766217)) (node (lf 12101460473106039078920) (lf 8855464076158700388406) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856929839) (lf 7453277314084833198088) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570256915) (lf 819747500218302504) (lf 8781532989073698357310) (lf 5570256915)) (node (lf 16040583343) (lf 6641602578033813061672) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1008926169741606984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089207) (lf 7453250294686092181516) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 8412634126500250615852) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1144031961552830550) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 7969849211738563002400) (lf 1409392645)) (node (lf 125905692565667) (lf 131955086458956) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412161093) (lf 1053941275965571124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 5903624711100845686792) (lf 15369789637) (lf 15369789637))) (node (node (lf 253963) (lf 3375485) (lf 891803991993270310) (lf 253963)) (node (lf 129205167038635) (lf 7822239228152575868956) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 8043699252721969889338) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203773485231) (lf 7453376393276635529224) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981046450943836164) (lf 98960878764039) (lf 891820484667686980) (lf 10182981046450943836164)) (node (lf 132503030833321) (lf 9371783751342576058408) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 131948912361544) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 5682272796012252938260) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805813389) (lf 139649252048936) (lf 10805813389) (lf 10805813389)) (node (lf 11585104751532957909034) (lf 8412697176895033917484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272277) (lf 1053965465221382240) (lf 15101272277) (lf 15101272277)) (node (lf 3277089) (lf 7010555464011580047382) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3162463) (lf 1071944679627145248) (lf 7231862348606289805445)) (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1008906378532159542) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974441) (lf 6051252706886319079432) (lf 1974441) (lf 1974441))) (node (node (lf 1433735) (lf 10469212171) (lf 7674737340853250474026) (lf 1433735)) (node (lf 11068532859376786292772) (lf 1053928081825792028) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114362968260804) (lf 8634085135074296856634) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507191877809) (lf 6493920523659648335884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256777044239291965446) (lf 1053944576715079738) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282405043) (lf 8634085125178692206632) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1080976068271980620) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 7010483405318030360596) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (node (lf 1482909) (lf 8855491092258906521644) (lf 1482909) (lf 1482909)) (node (lf 69825498701915) (lf 909801899774525448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 891795195900248086) (lf 3375405) (lf 3375405)))) (node (node (node (lf 756683911430455428) (lf 3506533) (lf 7969849213937586257956) (lf 756683911430455428)) (node (lf 819750800901554310) (lf 16107044966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661100425350) (lf 9371900852629469298742) (lf 117661100425350) (lf 117661100425350)) (node (lf 130857655943338) (lf 7969732104954111623176) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5436219409) (lf 14228217940) (lf 7453376415266868084784) (lf 5436219409)) (node (lf 7449485359) (lf 963856089010061340) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 1080976068271767624) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7305604284502109274124) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 1026943869403299936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170901) (lf 9371765739143089799212) (lf 12148170901) (lf 12148170901)) (node (lf 118761551593620) (lf 1144030862041202772) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326221) (lf 7674611227969055965204) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821505680) (lf 119858981978166) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551833759) (lf 1008905279020531764) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018385) (lf 936836691275677728) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162431) (lf 6493992588950267789338) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 7453277323980437848090) (lf 548869)) (node (lf 1335331) (lf 131953610063926) (lf 1335331) (lf 1335331)) (node (lf 1144019320927797406) (lf 1144013269854912564) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1585320401457315872) (lf 855777395541000234) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 106507) (lf 3457383) (lf 7674728330355460833316) (lf 106507)) (node (lf 3288670247) (lf 6346436651858344083484) (lf 3288670247) (lf 3288670247)) (node (lf 40136939708425) (lf 8855401025763917086774) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 7453232278088559411208) (lf 7315742797) (lf 7315742797))) (node (node (lf 10805715081) (lf 15301927012) (lf 7969903263730184568880) (lf 10805715081)) (node (lf 7449468967) (lf 8412724189696705167388) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 116555078336584) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309043) (lf 9371783753541599313964) (lf 4228309043) (lf 4228309043)) (node (lf 52232641470535) (lf 981902373356781654) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 7305766418486741418004) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3195211) (lf 7453232291282698944544) (lf 1335435)) (node (lf 29140078370853) (lf 15033172040) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 9371909858729212428340) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 114357061795920) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552868493) (lf 3506545) (lf 7305766428382346068006) (lf 112711552868493)) (node (lf 792726454291169416) (lf 810733699665920028) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99740291179273090748661770) (lf 9371999931821271629878) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 7305766411889671651336) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 92368305700904) (lf 8781541996272953114686) (lf 14161191059)) (node (lf 7583703087) (lf 810740296735686696) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595533) (lf 1144034160575987784) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577650871) (lf 7231979437793722482700) (lf 16577650871) (lf 16577650871))) (node (node (lf 1279039888305635348) (lf 102265856147496) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1107986125593821334) (lf 8265096202707324796972) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076770979996205891734) (lf 1026940568653824090) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 7453178242589612261398) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 7674728328156437577760) (lf 4630814725)) (node (lf 99517145063557) (lf 125358553464916) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 837769591081353270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 7453151213295266594824) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647215) (lf 3506557) (lf 936839988267057190) (lf 647215)) (node (lf 8633913991695816810634) (lf 8855256896282189807644) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 8412670162993851039802) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144046262788145326) (lf 909801897828368392) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117108525670533) (lf 1026919680415924276) (lf 8781623064364780814404) (lf 117108525670533)) (node (lf 1080961229026328720) (lf 1008898681950765096) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 8043735291414593568844) (lf 6107619411) (lf 6107619411)) (node (lf 17114775790) (lf 6125012668180596998164) (lf 17114775790) (lf 17114775790))) (node (node (lf 2214846487) (lf 112161729380396) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 8412724198492798189612) (lf 12819325083) (lf 12819325083)) (node (lf 12765696389844703002698) (lf 9372026976508780085344) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3342687) (lf 7453250307880231714852) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 139652607492186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 1144014369366540342) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076604459) (lf 7453205256490795139080) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 8781559999676346351658) (lf 7600842271574581133446)) (node (lf 11611234469) (lf 918820092736274460) (lf 11611234469) (lf 11611234469)) (node (lf 1695823) (lf 9371972912422530613306) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 7674512144379207122956) (lf 1007735) (lf 1007735))) (node (node (lf 819742003734659206) (lf 119856096297032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 7822230229749414133804) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486623764) (lf 8412697198885266473044) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178761) (lf 7969714097152671875092) (lf 3178761) (lf 3178761))) (node (node (lf 855771900802187414) (lf 119858847760436) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228341807) (lf 8412535051706494795828) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701855) (lf 720657312494387220) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309873) (lf 6051252716781923729434) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 7453367395972985421850) (lf 286739)) (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 9371864822732938641460) (lf 4228259873) (lf 4228259873)) (node (lf 15101264080) (lf 909823890007081008) (lf 15101264080) (lf 15101264080))) (node (node (lf 1155211) (lf 3457387) (lf 7674755351953225105444) (lf 1155211)) (node (lf 26940786647049) (lf 7527028272577902870556) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 8412724203990356328502) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194605) (lf 6494019600652427411464) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 16107233392) (lf 8781587024572645507120) (lf 14027071633)) (node (lf 12819243183) (lf 8855464061865049227292) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 981902372551442504) (lf 62128917192783) (lf 62128917192783)) (node (lf 958517) (lf 7305631306099873546252) (lf 958517) (lf 958517))) (node (node (lf 120409073901723) (lf 116558702215196) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691307031) (lf 1008900880974020652) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038939215151126) (lf 1008923971121053782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3391821) (lf 7453277327278972731424) (lf 1597603)) (node (lf 55528894275589) (lf 16107044936) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 1008905279423381556) (lf 14161633475) (lf 14161633475)) (node (lf 55531981545509) (lf 6051162634893771505672) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 7305793449980110340134) (lf 7527046280383705464964)) (node (lf 58827831861283) (lf 8412526031313100505116) (lf 58827831861283) (lf 58827831861283)) (node (lf 129206509478091) (lf 963872580610621498) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361574202983892762670) (lf 855758702299824136) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013756563) (lf 94562832187403) (lf 7969930293024530235454) (lf 12013756563)) (node (lf 7583703085) (lf 9371756729744811786280) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353681) (lf 1080987063388209224) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007723) (lf 7453367388276404027404) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397525) (lf 117659019165736) (lf 88521223397525) (lf 88521223397525)) (node (lf 450601) (lf 8855392013067104190508) (lf 450601) (lf 450601)) (node (lf 53332287348821) (lf 1144034160576086106) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 7453223278585886048278) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 891800693458386976) (lf 13221568645)) (node (lf 125906229436549) (lf 139652204838996) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 8412553067204515938358) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 7231799291609604079624) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 3408255) (lf 7453340383171314171946) (lf 1302673)) (node (lf 26941055131685) (lf 9371783744745506291740) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386380) (lf 8412679170193105797178) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129722499121) (lf 972852292611670024) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 954862087519248530) (lf 1144013270459334708) (lf 936857580453101638) (lf 954862087519248530)) (node (lf 3691421747) (lf 1144006672785145896) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 9371900864724097204300) (lf 14295916739) (lf 14295916739)) (node (lf 140204243271870) (lf 7305604288900155785236) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228112411) (lf 123156845821996) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 9371954890327439704108) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698561738) (lf 8855491123045232099428) (lf 14698561738) (lf 14698561738)) (node (lf 3309863) (lf 8781505945485701529622) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3473761) (lf 7453277329477995986980) (lf 1122313)) (node (lf 96218610196643) (lf 131956428636256) (lf 96218610196643) (lf 96218610196643)) (node (lf 98530627489893313900199942) (lf 8855355989767643299894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288167125515646877738) (lf 6272631650169745866760) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473613) (lf 12214951990) (lf 7969849220534656024624) (lf 3288473613)) (node (lf 11879686285) (lf 7896161312436369653788) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 9371999934020294885434) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 5682272791614206427148) (lf 1007715) (lf 1007715))) (node (node (lf 7896026205551422750854) (lf 131948912115723) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6863008549520194945170) (lf 9371756731943835041836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 1008922871609426004) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 7453223277486374420500) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 128654940913716) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705591) (lf 837768491569725492) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 909811795379175450) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277113) (lf 7010483408616565243930) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7969903251635556663322) (lf 1106053)) (node (lf 11476983971) (lf 12483084346) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 954862083894837300) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 936853183950094398) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3285391) (lf 7010555472807673069606) (lf 1155085)) (node (lf 11342766245) (lf 774704902646890524) (lf 11342766245) (lf 11342766245)) (node (lf 12101460473106039095364) (lf 9371954895824997842998) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 7010555456314998652936) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 85771235688476) (lf 7674728344649111994430) (lf 1543675923)) (node (lf 16040452267) (lf 8855491083462813499420) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 1053959967663112264) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 7969732107153134878732) (lf 8523800631) (lf 8523800631))) (node (node (lf 8043618172539944263818) (lf 125354795368476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015642841239) (lf 1080958476085690412) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415303) (lf 8634103164865969160278) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 7305766425083811184672) (lf 1409359877)) (node (lf 95119098552483) (lf 123158993305676) (lf 95119098552483) (lf 95119098552483)) (node (lf 55530236715075) (lf 8634103146174271488052) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604253569890156580) (lf 7453115184498247565320) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 253969) (lf 3449251) (lf 7453376409769309945894) (lf 253969)) (node (lf 90068884532266470469812234) (lf 6863008536317934354460) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314768067) (lf 1080966172667084858) (lf 129207314768067) (lf 129207314768067)) (node (lf 140203907735759) (lf 7674728314962298044424) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801122323) (lf 94567060521004) (lf 8781623061066245931070) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 8412535045109425029160) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609906966672) (lf 1080989262411497544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 208915397509228) (lf 7969903243938975268876) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10537361549) (lf 11275124776) (lf 10537361549) (lf 10537361549)) (node (lf 34638576115755) (lf 8634040091381441675308) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622509781) (lf 8634103170363527299168) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178785) (lf 7453232285785140805654) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 909815091967901728) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 14362132566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377182341) (lf 954863182198407222) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974501) (lf 675614717204676616) (lf 1974501) (lf 1974501))) (node (node (lf 1433739) (lf 3539327) (lf 7453367404769078444074) (lf 1433739)) (node (lf 59926403964965) (lf 1008892084880998428) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 8855419042361449857082) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792527724592) (lf 6051198665889813790732) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1237015) (lf 1144014369970962486) (lf 936859779476357194) (lf 1237015)) (node (lf 3959873587) (lf 8412670153098246389800) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 6125039689778361270292) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 131952938975276) (lf 6375858207) (lf 6375858207)) (node (lf 1532077) (lf 9371972904725949218860) (lf 1532077) (lf 1532077)) (node (lf 120410617757850) (lf 9372026982006338224234) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 7453376400973216923670) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 7231979450987862016036) (lf 9740205152082650513412)) (node (lf 783718705347707014) (lf 131956697071716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393151171) (lf 954863183406465078) (lf 118211393151171) (lf 118211393151171)) (node (lf 129207851638955) (lf 7305649318299359805448) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5435957257) (lf 1138760) (lf 7453367408067613327408) (lf 5435957257)) (node (lf 3288719403) (lf 8634031075386093895708) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1026932871938015304) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 32437673615379) (lf 1026938371845161046) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557072917) (lf 8412535047308448284716) (lf 3557072917) (lf 3557072917)) (node (lf 118761551708356) (lf 9371972926716181774420) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244301) (lf 6494019607249497178132) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954589) (lf 12214403126) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551866543) (lf 954862082686779444) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424395685918) (lf 891800695404544032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3473723) (lf 7674566195271317061658) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 7305649331493499338784) (lf 1597573)) (node (lf 15235113123) (lf 13690830920) (lf 15235113123) (lf 15235113123)) (node (lf 97322144410151951708749891) (lf 8412679166894570913844) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913024067) (lf 936857582399258694) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017446539126980612) (lf 3408241) (lf 7674638259462424887334) (lf 81000834017446539126980612)) (node (lf 97318121808009) (lf 774704904660156444) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 9371972910223507357750) (lf 1663051) (lf 1663051)) (node (lf 69826572574823) (lf 7674638242969750470664) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 82814444134824463330082835) (lf 92368037019688) (lf 7453376422963449479230) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 6715389554328785485864) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 1026940568519524424) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023639) (lf 7674611223571009454092) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236565) (lf 139648446742556) (lf 18143888236565) (lf 18143888236565)) (node (lf 135801968320663) (lf 918828888829296684) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 9372026971011221946454) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162395) (lf 8781559987581718446100) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 855771896439357472) (lf 2483134469)) (node (lf 125906229436579) (lf 139651667968076) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 1080962874132447284) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 6493920521460625080328) (lf 15369789605) (lf 15369789605))) (node (node (lf 385035) (lf 3391869) (lf 7674755353052736733222) (lf 385035)) (node (lf 129204361715875) (lf 7896026204447548293148) (lf 129204361715875) (lf 129204361715875)) (node (lf 8634058123378647646346) (lf 8412634134196832010298) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1144046262788374734) (lf 7674737322161552801800) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10182981059645083369476) (lf 98960878764043) (lf 8781541999571487998020) (lf 10182981059645083369476)) (node (lf 132503030800529) (lf 918826688061177896) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167571) (lf 139646433280072) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529118) (lf 7231799298206673846292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10537312397) (lf 98967589650476) (lf 10537312397) (lf 10537312397)) (node (lf 11585104751532957909018) (lf 981879283612598316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123159866687700) (lf 1080987063388258400) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178789) (lf 7305703369191469744150) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3211615) (lf 6494001601647080685604) (lf 73735)) (node (lf 56628003282983) (lf 123159932829786) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026937276495052932) (lf 1026920777310076982) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16107995304) (lf 6125039683181291503624) (lf 16107995304) (lf 16107995304))) (node (node (lf 1695879) (lf 10470121500) (lf 8781541985277836836906) (lf 1695879)) (node (lf 11068532859376786292748) (lf 1080949679992668188) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 936861435992506508) (lf 9371954898024021098554) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16174948529) (lf 7010429357724455305228) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517546408279781031942) (lf 112155286896647) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 1026913080863129640) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 8855491109851092566092) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 7231844334202947633172) (lf 3293443) (lf 3293443))) (node (node (lf 12819112095) (lf 12080185396) (lf 12819112095) (lf 12819112095)) (node (lf 1417373) (lf 9371999926323713490988) (lf 1417373) (lf 1417373)) (node (lf 53332690034719) (lf 666609718516678668) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457325) (lf 7674755344256643710998) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79174032212100) (lf 3539301) (lf 855774095462613028) (lf 79174032212100)) (node (lf 1384489) (lf 17046683750) (lf 1384489) (lf 1384489)) (node (lf 117661570228358) (lf 8265105215404137693238) (lf 117661570228358) (lf 117661570228358)) (node (lf 129207784521898) (lf 738665111987978248) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9731940489) (lf 14362402902) (lf 7674737344151785357360) (lf 9731940489)) (node (lf 3154468903) (lf 8855401011470265925660) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 963886874261880904) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 7453178237092054122508) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1144039658738401380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 99517816152213) (lf 837764093523214380) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 8855491114249139077204) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 8781415872393642328084) (lf 3162383) (lf 3162383))) (node (node (lf 123156108132508) (lf 123157516910646) (lf 123156108132508) (lf 123156108132508)) (node (lf 860289795624386718) (lf 1026919677798449204) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018337) (lf 972865488294707232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211583) (lf 7453223280784909303834) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p37991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f604a84bca58f0e2c13652c585164b0e02f80c90efe22e43b38075000a096a960c73d0bf14856064921502b5130604a84c0a57f01ac18680e6a573073c04492b8a57b0e2c8f352bb872647da95cc11b0726491295bc2b9001e05f295ac6991a854ace01a809ea563491c3eb52ad89d2017c20d92aca55f017c956c48b08e14aa695480c8a55720dc28f51eda3da0322954c783248e01d2936c05f0072082c93682b88f131e2406452a780be056a952c667095546263009188a547491c41d475b80be1d6a950c77f0191096e12d8266a5334a6406448ab918222ac37d4b3187d62cc294fc6df06914a7602f8285007201c294dc0f305120be48fb521d8d960d228fbc05f243a21943e78265001e00148fb521d80be1dbc3ce921ca427484c13552998f0a200644b8800a52f0bb494ac6df06894a4e1668340a523046c0e6808b07720e4c0be927f251f485c3d151fb802a03248fd8754a51b21943ed528b83ca0e8a944c0e50a71203e45a880e9037200c40d52878db60d22918d23101911e063c080c8a313032429191890efd4a0e02f80eb25054a160678340a507026c0399281a48e1dda93fc11b02b149f62a385d90b91477e03591dea4f70c3c20242b181160ac23f9c8c10fe549e644b87d88103019c0258109010149de1599275813649ce3ed88650ef549c608182ed068149be047810305da48ea3b0c761107949b63ed801510ca1d7a935c0cf01b601f28efc30d23bd21564608854a4d3485c3eb47878f0e0322933c85110e62352420c8c11081499613983a28e871c542f18742a4c70124930c0ff2325497e1ab83ef077d4976080920aa4b71404073525986ee08c292bc04b0105483607f920ca3c7033c06a91e2a4ab03248fd87d4a4a722e43e95251809a46ba927c20d0c9609b2926c0c92426479a925c8b50f9549263dd9247916a1daa920c06305124902922c061019248540af47f1919a1fc2921c10f0c1a080a3f2c7d50fca0cda920c03700e11dd645d87748fc71f8c19b51718df61cdc8b888a8a47f1d0c465c73722e2232a91ed16d10e947c637d91f110e948ee02980aaa473022c031820d24520acc3e4923791761f52909d2130f9548d60319228a46707140d080c9013a48c63bf88b90ee54836047804901552f6e54f8ab1045a2c2a58ac69b16291d8e34d8bda8ec303243b187888ea71f1c3e787530ec21d9c40c920c902b1e0c064475b81921dfc3c187530eb61d9c40a920da41a01d2917c0c908e21e0c916c8b5102948ae3e78865103148a61068266a44f06e40fd52258836162c23a522380c200d407591e4a443012c8ca521f80c203d414980c90efe1e0c3a9875b0ece1e6490ec0710006056290dc04d23191f9645d87e480fb012c03e5219812a13f40735211a422032290bc8b50f3148563cc9213916a1e0a908c785241f469c0ac47e78ec21f9a906c00708e12dae3528b6aa417023c0dc91e28f2b22e43ca475780c21d5a904c061007203cc8f2c071019247943b35207912e1e928f9d1f30f8d48160e68158a40722e43e3520180ce01f28ffc8bb0f41204645c8810a3fb03243d091fb91761e023dbc7b703e947b68f68786832f02440cb4757823603243bf87810f061d4c3ab875b0f6e1e843cc81f502fe17640ad51f98242059a3cdc79b112e1f328fbc15900e247d63ca91f391721d9a3c7c8bb0f1d47c646688a8a3df012403f51ed84ca47ae3b087cea3d3233c445c8c11115096e3e780c90ec21e1a129c253003a096a8f3c20d04c91f8e06487e323cb22e43bf51e380a202aa8f0c06b0632477e10782748107019c04151dd80d60c64107827691471b4c3b2c7651145476e00f802f04a1460602791808807142426e419b8122066a200c40301c210028ecc5b90e55475e10c821b0e1147560ba81a6a3a719741a051d18e3211a42c651cf8e421caa8e6c213006122b638b87428fd31cb43a142158e6e08543f44853915a1bea421c8b710851eae42988cd0f55472e38e8748a39320fc8e3c8cd10a547162c6883f1097233442551c3a37e1c228e0c8b70fd146fe015802d0c5546f618a82c2a3770c4c16251b988a213728dbc4b509b946d6396873f0da214ee46588cd113914c629880d30a7546ce38685b10a7e15928d8c01b005a116a173c21105ce0b0a8d7c0670546020a1bfc37f024a052a2d4c4290b5146b604a8503085213023fec8b90ff907f606980e303f946ae083807ea353205c8d3c8970f35469606c80df0061468e34591a18e1618ec8cfc73710f2085645b88c28427084c10a870888f301b42818478a33b041c8cdc1dd03f54666093855ca32f13a42905195820e464e033807e90bb22e442e4205824205320ffc205019e07fa8c8c71d0e55463e0338109053e02028c6c067054602028c5c10d068d462645c8836a30f0c4436345a9812a140c25c45a38b521bfc2d1517b812a108c8bd518589fe460e036842108f54606033810b010145fe03384ff08f545f6033810b00fd45ee26a84fd097145e627f8478a2ef093c11f8030a2eb171c8b9c73710a645c646688bca2df085c1614877918221da3efc7310d2a0b7439b87df114a23128b6c8cd119545ae2a78551006145a6347832f0dad459e399835707ca0ef28b2c217062609f28b1c7310bb2151c2e351618b6614448ae515f8d1a13328aec469092d) (ReplayFast.packedGroup 6 0x1d4645c8750904b22e4448480b917220920ecc80b03b1047e405811e9013202c40447fb90161fea3f6c80b0fd91f8640587e08f67202c3d9487190e621c242cc87310b121464398850908f21cc423483590e620d2411c87310451ec643987b0883f229420f488f914a223a443c8a5110d20ce452883290432294410487b914a21ea3afc8cd0ebd222646688889103233444048039006226a433c80310cd20f6401883c90cb219444c47c590ca1f12431c89710c51fbe44b87ee8f7b225c3de475591761d523e0c8bb0f811cde46487369167231c39b48b1917e1cda457c8bd0e6d22a64628736901b230c39b46fb91661bea3dac8b10df51e2e45786fa8ebf22a437d441f901a107a0ecc7b503b1047e3c5811e802b1d7c00a475d8eba00523acc75900291d563aa80148ea31d4400a527f80c64b3a902c11b00c2481293ec1c5263d49de07f927580924802920c4ff25a9483e398927c8e871cb43a151d98e3e47628ddc093237546f604991bc86ff015c1bf42e781260b9a8f7c05b231945e603691788973025425c40b3811e02ca057c08f015d09d603582748977025425d44bf812a12fa13ec06b04f909e6035827884ef01ac13b427b80d609ea165c09305950b0e04982c2858b024c16242c781260b1a8b7c09322dd0b2604982c888f701b423d416780d2059a0b6c06902d905be034816e810b019c04240ad811e02b2055c08f015502c604780b082d701a40b5416980d205a20cac0910329064e0488192833302440cc447d80da11f223fc06d08fd11e62148478a3cf042c90d5165809e46523e9c06b22c91f1e0dc93068f330c7492d476b8f321dac8f790a88f3f0a2407c81c5041a022417c80630232067c01b92410ece22e43a8879f0f8e1f4c00a91e7263d47be876920f219e0834804808921da0be49918f8923de3ca407782d1007a068c93b5229827a150c8b851efa6463e24804877f1d5243b40ee90cf260e06748f781d1225547be01b828901ea0464106808905f2018c70a8e1324821d9c45c87510f3e1f1c3e9801502fa479e0bf922923ce0acc30f854907761c6c16991708eff040403491ee8ed71e643bf92b726421dac905927524fe022417d83b9041a0ae4989828925794c6e79b85991e614c4e17d8e67262638da93ac08905f6425474390271e320ee407a81a1006a0b4493a476ba5ea4c8c17d808b26363d448008e5b1dfe083416882b30fae22d43b59318a637022c99182fb039e0ee4992820d05721f5c45a931aa64f391c0d18e36a64b022c78c8f7505a204640d182b50f4a05f2991c1dd23f301a48fc52b78efe4adc990d007213a1f2e864808907720c1410687caa63f022408c819f02f94ade95b92f4a62f189c01852b78efe4c5c95b920b041a022c17d83b90f970ae43eb88b50f954c762078e66a62f4c5c3cc531b85f61f2e3e5806307164bc48f3531981ea490298bc1dd262b06f4983c10103f53236080808f05e202aa3bfc7990efe401c646909ca35701a40ee8166991b4324182820d191a01a40ee919d02ce067408a93008eff1e64983877f235649fa3bfd1ab0efd4c4e07782d103421f6a988c11502424c04987d30f0342067c772530f9e22068c7b147db81160ee415c87db10ca1dec980800301354c3601f82308eff482c106808b00c60bec1dc82b90fae22d43e5838b0efd4af63eb88b50f96018c17d92bca6170acc3ed88650ef64b6404d530985a20b3c78a53018116073c1dc930102f94c1e8d592b7881e409a94cc60121851e8604587bd0f72225c45d87d90f424ada8d5c06903ba059c00d91aaa4eb49d415a51ab80d246aa3ccc799215243b480490cf0ffe3f22907c41120711ffe08d81cd05f2018c1c7828723ce483c3e647d5859a49723ccc40b200e42748648fc10112073c1dc811b00c60c14106839305724a643eb87d5116a22ec3cc87ff02be0fc42f59108a60b48847ba527f881e40aa3e7d27f1f4e0e4c0e982fb0f9e482e2078ff48f9f0834045806301fe0a1c8f387cf0f96219445a879d0fae05641598117059a482c7a8527f841a022c17d83b905721f5c45a87cb00c60bec979877f850e479a290c1cf00c60e4c93f40c981ea01c401d9115011e0b3405784c309b644a489580c909da18043bf88b9106e0cbc2905303804200b423d529981124c0a91dc08b011e0ae415a820b059a48ec83045e98bd617a494c83f0890301b424052fb85124bea981c18526031e9415c52ff8aa6175293cc6b10e991e9693c87a4a5fb102c84e52fb81ea47da978c28725e14be60e692f7871e47da97ac40b21914bc61458e9c991b102c206902e989b4bcc97885d3191a0fac62683d30e0a19fa979c38b071a3eda978c5d3191520b6401882ca5df22e43cf52ed822e0562975c02d0036117a974c04d231d4b9e0ee80e6a5cb083c12a5255a4aa0ae2971c04f22f94b1e03192c6819303f427680c88f0b1e14064529180c64a42918c11109fe039a04fd231013d2ade1f68ab680ff01a403f52df81ce006403f478380be032402f877f0f0622e445a87670f3201c496f8158a5c31b3428f52df84fe0e1413a52dd8b12161c8b852db90221d9a96cc19d03f54b5e08780e6a5ab01ac23f52d38aea0532968c41b2549484e90980c8a59f0bfc8f352cd82224b22965cdaf08d2349a413c8bb104d4b26049830b01cd)) (q (ReplayFast.packedGroup 6 0xb4415987d7251a492c3bd8265070a1f949808fab261b07948fc47e59e224c3c9308f62802b083403182f701161f9471b82d1114a0acc3eb928d242e492c3bd8265070a4c349918e53039a046c0ad87870afe11b42738ebd09021054210801500823ad2986ce37264e4984723518d90121cda3f2c107231a486c3f252f5a6023bc2976c03d0346026a3f2c20d05ee4c2415987d7249609941c287e503be27541ec92f50cf91f9610693090fca467410682f7065e0acc3eb87c32496099498083ad1f5e4c34778518da31a0bca930c03d0135463610682f7059a0acc3eb924b04ca0e140ef83db07ae0ffc18e867d05460eb459640ff819203fc028918d24c2399a8c6c1df0f8d1a869808e5281ff0dfc10680c925da399c07f80490d421f94167918d20411f9617b87e505651a8607f808f26420cbc033820d00c60bdc04588a505661a8494687872653074482b46a189ce1a84073831d20b14c963458890a643079498fd3011f554bb69768e470ed622d473c4837906e147298ec1bd01554c4e16681bd24194c061c792fda4fe1e6c90252f5863a0ffa976c10125ab01248c9485190a21ed2968c385076a0ffa967d1c70bb6171a960c105257b136c05752b7892a122c86090b70aea190c959c42108bd4ac6105803924730acc958807086ff0dfc91c52a1807e082c939c09b24e60aca91cc411204d3836166819d24190dfe17b80c91c1a3c6416880ef06fe48e413f810725363dd40d1803d01361dcc92982b3041641848afc04d24010dfe78c80ef05a24a84830837f1eea068c01e809b0eee491c8af80711d0d457e026919486ff3c649108e87006a4a8483080ef05a2077c17b92b70196033408790bf22be3edc090932302d20e74959812100ae0dfc0ff82050a9616dc10987090aee109c018515f839a457c95cc4ed21854ade01a81fb25670674957c09b0eee4a9e9238070a54303bc16882f7007e082c15987d7251a491c90b87c30ef608c404d819d075a48140388fb7233a3a1a91cc2931d0d43b621384250e11383e03891f5240938369318e87052603240ef8e0d116a4182706c76b0f8e3dd23e5c7230e8d1dae17b82cf008617b61058377056608c43e187d681931dac1c2923900c603243e590ed200e43247068e0f1e460c041dc81cf0112083415c87d70fb248dc9259207100209b41f88713254240bc0d080ed03021f6c3c085ed05b21aa4952c8cb0e7d4a86876820d25063e0c18083b9070a0ae43eb924b04ca09fc978929b820e012c9005283834648aa936c8b31c2b21c430247cb8f96385292fc1dd033a068c7bd812124bd48fe41a88b2a41706748ce47cba4720be4064876b070a08343e58eff05a2482c15947cb841a0be43e5920b8fae492c14382648f9f492c93f47cb85720acc1dc82d11e51032691c87cf019243b43e590068193032470ad2f5219d323683388b580a606f4646479f859a0942286d3190f8e3dea064d23905f21f3c031876b070a022c106923f24163aa47098e15201240e414480f5116a07143cf927f1f923e243e487cd23d648dc3de876f0f0e0acc167907b059a0144936819d01ea032403c81f5020a1434894520ba4160a2498e520b841a0be41c2927f0f9248dc15c83b9241549b609091e324bf0dfc927c1690e4e0e8a91fc20d05f20e1491f8ea9051249fc3e491eb246e1dbc15982cd24ba4c647c4523f870a4bc410682f924fe1f248f592370ede0ae415983b9059a396c92e93191ea148ae08c88cc8f9f012491c876b070a1f3c876900721920c041dc820d05721f5c925826504fe020a1d0c3a10e020ea23e7c7cf0816433a3ffd22b08e1158e2b189e28f9f012407f807f24721f3c7e487ff201148e697e90a88193017c064478380d61e0a2f4c1d70bd11d5e0e887568fb70c043ed409f810e027a12dc06304b5484e0319212a4671cb491f523181da48ca912c04b2325488e045926c8ea701943a95209838e48228afc0872445233618093009193023495248c7811a4b42462c4fb2581230e18292b89183019492748bf89e6489245ec087250522ee0e392ec917301b491848b7838e4a9a45ac1c7253522c627592ae915b021c95948a585fe48e244dc73324bd226639688ac80eb017c03a407180be01c203bc05f00ed01ce02f807280f3017c03c466f8e5e19ba336c72f0cd919ae397866a8b8f1cc42e346378e1618da31cc70b0c7105f6044817c84cb018c13240a1810e028215bc08b056d0ace04582b282ff02240bf418581120612238c06508e1026e043809a894f0234253446f80ca11ba23ac06508e911ce0328472830302240c0426980c609a2136c06304d9099e031826684d7018c135415f80c2057a0adc06102b50576030815c82b301840ac44a5811a1292254c08d09510276043809c912f14548af43798e1e0de22b4c70d0ad115b6386856c8ad71c342b545678e1a159a15cc08b057112ae04684aa8e7f1cb439f43bd8e660ef22e5c7310b95172639885c887871ccc1e143c18e660f021dfc733077d159638685648e831cb43a042b581160ad20c1c089030518ee385863a8c671c2c31946358e1618d203ec06900f9214e45b8852910b22dc442484f916e213a40fc8b7103d21e645b887891232304458482f918220ba3d6c8c10f591d6645a87588f8722d43e14791916a1e42439c8b92541) (q (ReplayFast.packedGroup 6 0x21cc09091eb0ece49fc03c8385092a05bc2cc9106a21304840b750f7a1924c047e090f701d203ac79181e5037a07ea87bc20d01120bfc03191091e4600d403887670ed2480c92987750f1e49fc159838505aa4c8c8378f830232068c3a8813d013a10542af84c3087243dc99bc05b08b544260f28069041a0bfc03191090202023c04481d126aa139c27d9336a6ab1e0443992370ece0acc03882cd006e49747c1535389f644223ccc1e500d21e628d7c04d0105457e00a915f205e43248d780e901da4b5479152d789ce13e499b51afa13a401c81782ff24c63c8c0d09353254246bc83747b983ea02743ba87b8a2bf005484e810725ae09fc141915f20dd4b5e08380152192427417f935525ae3c8c078910525c643dc020922123263e0c026906f26af0b542f65355802a432484e9007020e0bfc96b8f2323264d4e025804d1f0641bc0d192a0a5af0054864909d200e4c043bf8fc0a4e7010c3b5c37702751436876845e86ff46ac03fc01b2325005600a807f082240aa169c4db05a503be9a283bc80ff0dfc00a8287200a0be428680e901fa03bc07a90e11e3a3a4c024876b00fe48143ce91eb04ca08246fcd1e720cd1436064837f002a40146fc850d1e3a49cc03182f901120a1c749803500e21d9c43984e725f23eec0ef92d702d200b424090db09ee439296bc4e700d23a4c0ef90e509da13ec27b90e121ce436c8c2831d0b32435c871849311ee4b5a9a3c3ad0275143600a837f200a37e428680c8a60f0e741cb8708883f107c3c5450d9d261434939c1d121c91fe6310867e8f8f0224031803300a2014c02a80711ef6419c86b8769023208241bb878f0f821d5409f843b04691436080808f05f20a1c97c8fbb00d2077c044806307c614343e393070ece1da47bd819d25de21cc3c78119006e05fc0be84e7027604f42a080e706ea0c741de90e70ff213ec9a34df9802a40146fc8f1d232a00cc025804d1ef6419c08c81a305b6482e1bb809b02761e443bb4df9820e03241bf8015050e401417c80490ed637e40e6807e9bf3077c3e38f7b023201246fc8265041246bc8334df9820e1f348d3815900fd1dae0248107071e01fe03f8fba802b0dfc10682f90ed60b4415987d72496491c0778097002a0a1c93f8411070a0e3c7fa8fa726463d446fc803d1cb6482c939476b88221daa951d2a30a391f3e3eb838f0f9d1dae00a8eff1fea0dfc06481df0f8e3d44143876b116a3ffa914c0512451492692481f4a6a3485c9a7c38f24094a8616a92a0a69b0d441de4dfb8d96197a236c20d00c601c43b38795240621cc3a888b7246a139c20a857f08da37ea939c2d124e50dfe800837f21294d2e08282ff041a018c019803b21ee136c05782cd056622943eb9237248e1e048c2807908ce43f29a4c037038a022407b82ff00c601c43b3933b10e54d1e42c85c6a68b1fc44575343805e117299ec8730f121d9c40d933ca683125403c533f8426095299ec075000e11ba99dc4ed22114ce62c5815ea66f039c18e910aa55721cc955532f8ff61bea00ac41100294a3e2f085db02b64a3c0bf531b89da3b1a98ac38507fd1f963f283fe802b0dfc1438014a47310842404a05a3ce3c52169c2cd015d00561bf820d05ee005407a82d3140a3c44168803524712816169801506fe032450280d1021e077c07a820d05ee4c5498c87672406494c13282b3070a0b4499192f4a63301c403c803525ea3cd4090849509164c6c0b4531583be0bdc6fc92d38ece3cde10692d29bf303d498c8071006a3b92502c2d3002a0dfc0648a05041a077c6fc80f5265e3c5402b92f5264604841ce8397070a05a493f91eb0ede01c403c803b1e5e43b498a8f370b2a15d4384864108bd4c5624a848d1e6a3cc4985c4ff08f537ee2408f30940b03240ef82d3002a0dfc1068df91dca28141c2927f23d61dbc98c4df981ea0bdc04582d1006a4c2a502c0c903be07ec1ec83dd07fe0c7433e8a05075a27ba169d315002a03d41bf80c9265e408416993011f5607946fc8dfaa5a7480c929905584ca4b4415c4df9820a414c090805302ce0e1493f91eb0ede01c403c8df900761254052904525a641526fdd3011f560484997902101ea0bdc6fd5335859a48a60df80aa9bf707940348053011e08340b38169070a0e741cb927f0f9247ac91b876f056601c403c82cd007602bc82284db21da414c01884950916084c82a8593209537e603880790076125482290550c8615d423047a582fa1e9415c42d3a62a0054997902100a637ec6fc80f506fe083403182f701163d8c08c9319006e1d9c3b4920324a61d443c78265246a0acc15c861f0e360b3416983bb245206740b980ab10e6041482984ed20ad4c5698a80c8a667084c12c5331a48e01d298ac1df26294cbe07a82f7059e4ac2984c7cf0fad1f9618e87468d4317ec101401586fe005407480ef0d423c4471b87e5009a01fc97a47e581de083417b93091e2a0acc3eb924b04ca0e1497a876b26463b92350c01501fa0dfc06486a11cce414c3f2932da3ce40823f2c20d05ee0b3c15987d7249609941c293010ed63eac9868f628d430dfc3f288b50d414cae3568ec88d43083417b8e79059e0acc3eb924b04ca0e149958e4726461a82995c76b1cf14c869808fde8fcb012407fc0e9232500561bf820d05ee032407f80151e22) (ReplayFast.packedGroup 6 0x17a446142aba41a012419c92008193005470190011c0a42540648e87086e3c6401a80eb056a0c3c86086a1204e0714299879f01a6044485f8f7500e622f43b3876d05b20aac97787bd02fa06040fa811d0c0245d27bac491091642c48c190b68f3f0c0c86281c501d600d47028e0324461d9c3b4876d25de1dd43de809b03ea0b3416c82ab068e05f40c088af0dba04748e390bf0c02171a299c015200242540648e87086e3c6415a86a1204e071486080eb006a017c04492a120c214cc08890bf0f3e01cc3b387690eda21cc3ba87bd013a142c0fa479f81d600d402f8491091642c485b805b0c861084905845d0ee6130c04e4533802a40040648e87086e3c6415a90c101d61a8481381c5006a017c044879f0ece1da43b688730eea1ef4273809d03ea130c2fd850b0a6642fa3cfc1c521820c3c075803500be0224038922304fe43141a082cd01361dcc3cf88728d430054800909501923a1c21b8f19056a430418780eb006a04340ef8f75220e031c18190c524461da43b88775107a026c16682d5068e418436586dd217e43f43508522a20f005484a80c9086e3c6488382b49eeb04348008e8721820c3c07580351eea046488380c3060643148af922380e209fc9435107a002441c743520b81124ae4439515f8ece1da4977877502fa0aac04d5107821a430418780eb006a4a8483091070ed21dd404d910b859a3eda883c10d00e2432613f90c2a18306740d09027215304343d342b581923a1c21b8f1901d600d484a9001002a42a418083b9039e0ad495087d51d3a1e8483087730ece09fc04d809d00e60b3426190c91eea43f485f90c10222409c0fa85fb0682039429950c181923a1c84a90a9060210dc78c80eb056a4a84830803520021f543b380731d3a09fc3b9809d01360b348648f750376430287ec05709224adc85850c1802a04348009095086e3c640648e87006a42a415a80eb1d3a09fc3ea877301360b348608340a1931f543c68119250604ec09e820706e210f4128805b21610ad6800909501923a1c21b8f1901d600d400a819d0342409c08682b500e209fc14890612182430e1758340a18304347c1c0e103f50ad60d09027021a42a40e783b9060203ac02f80890ece494c43982b9056a082c16690611f063ede15083409f070c44862879f89f6430a21bc0c91d0e005421b827f0f3e0c3c148927120c11e7e3cf9027081a42a2791c6df0a711e7e0de80c91d0e10dc00a926f0522418221bc0150206023c0648e872002425421b902701e61e7c74e90a9061e3c8c01c803720c23dd40df926e9e4703cc0e2805f011201c43b3876d248e1e5497787bd03ea3c8c7db811b116e05fc2ec90c29e4701a40f280e709ce205418190c50f324a6485f4e9d8faa1d9c0388003000a23323eac3b906024bbc9298f23001e0ae23cfc103033a067c7ba80510ed70bbc0554437802a040c04780c91d0e42548008e9d086e42a418781df116a418401c876b017203dc85f88b9216e1e7c0dc90fd1ee91e7e01c820b00be080430690c1091a01dc3b3879f24a63dd43ea82b28ed701c43b4878f0f4e06e47ba81190ed510de743843703723dd408c8037119a3c8c103820b0f4641843c8805305da04ec1b882a104a13c8e1dc81cf02f93a7600a810301924254800819d086e42a43d3c1df03f51e7e3b487c10f1e1d9c044811906ee1d441188235027e0b3421d879e886f3a1c93790610072040c18083b924761f5c92380771d3a48ec3eb87c30072082c08c83770bda488c11a82cd086e1e7e05580552161032600a9095021203247918f1920021e7c81381a1081a42a418787a71f051dde3bb8791076204ea3d3c0ed04fe4a84181928721891e7e78c827f0212425494d8f750232068c3cf90a9061e0d243d391af20c11e9e86480f10dbe42fa3cfc1a3007a046418083b9039e4a0c0be820704161e8c3d390610f224a34026813b056a0dc43cf4f23819209fc00a8793821249d2064d09501923c8c00a90271e3203b480081a102124ba483092a10f2648947ba4f239e460052882c1bf241943f62f682cd0dbe0d1a3c9c20b0232010c1bb92730f1a1e4c97787c524fa0aac1185007861e401a15bc41708dd032600a90952002032479182b71e3143de01e93568d671acc07350c9807a0b5490542b783be0c3c08492e903f6080c830819d0bf600fc16a82b7017217b47ba909d854a4a6a15bc2d5007e082c950809b0186031c3bb8773242e1f0c929885d04620adc1bb83b51eea0ffc20283850e7248148618fb70bee0484817c57f02d1401e14f92709f834c4c2f64f2382124b52064d0952002005485480c91e323c8c7c1d2e920c13c8e10592832609032684a900121520054974906101923a767ba8e0d85de4972064c20b0602046402188cd1c1a17b200ac015200e0224864909d05fe018c064915f1d3a4bc49808fc103ca43dc81781c501e63e0c7918035034201c43b387690eda21cc3ba87bd1e6e139c04e81f501a2130c2fd850b0a6644127c1c0f3038a079404482ff00c643f4082910526923e0c0908167070a4cec92650fd811e03cc0e281e500d2022417f8063220e43f496b88730ece01c403c934b09164412883c08f01e6071404482ff00c6441c882934b0f3201c4885876726a621ca883c0f3038a079404482ff00c64d2499d8f830f0e)))) (q (q (ReplayFast.packedGroup 6 0x48dc2778780867306e43b98e67038a0ce472981e500d20c3c3bf8e370342482a3bfc1c50f751dce0dc82ff0672394c0f28069061e1d5c3b98e37254239e486481b905fe0ce4729875700d207943b98e37254239e418782a106921b6c33e89b88eef07940dd81fa8ee70c3c04788b501ce39e427382830f420744763475783ca4b6219cc30f05fe08340458063039a4d3c9808797234e09fc91b878505660b341a286db0dbe3b242778ec483730c3c17f81b906721d5c3b992a10efe09fc03e82ff25424ba413f8f6f023200f43bb929301351dfe9749021038a0794033830f24151dce0f28097061e0bfc106819d03424c3c025812100fa09fc14f814b20420dc401f82d51e6e1efc118475786720bfc04580630efe1dcc95087571f563ebc7f091ef23ce3f4c7ef8041099613b49184757a5d2046c17f808b204242449a78757251e1e543db5223803248027bad3011f5d1dce04b81a1261e3eac0258f7486730c3c17f81df067246740ce92a10ee609fc7f1c3df06811dce9748067061e17a407384e70f42074484845e98032464a19cc30f05fe083419c827f25360d0416682b30fae4a3490b877b25da14ce9a78f408673077c18782ff1e6e1dcc96c92a105563ebc14f929b06823d041669260837306e419c8fe30bd206e47f18f11038a0794033830f0a66482e3ea802503ca0c3c17f820d02ce237c486838524fe1f2491b82b3059a0d1c82a915f8d6219f27f1c1e500ce0c3c17f820d0116018c04780e709ce3f8c13f915f038a1e1c946918fa5260aca7f1cfe322eb07149944fe380ce079418787bb811e1f5219cc33925ea17a614192e91e290ce63bf85e906721eec8038fe28f77457c17f808b22ea1d5c08d928f03ea4d443dd51758506401c848515fa00e441e141902086730bfc106819d067249bc16682b30fae485c9a78fe385063eba2f4c77f061e0bfc106808b00c617a49808fab1fc2441c40a87870f0a492c94688650f7a49fc15c82b303ea0e141da82cd0c0210041a393210e721b2c36e86ad1fc5441e7f0830f09f613b47f193210dba43f617783468fab039c27387a08eff07140e68faa8373019c18781df03724ba43bf8f1505061f5407384e70f42074479c505587b210123eac2a511c91e8617f820d0116018c40a878724964a3482a41b983be0c3c17f87a7033a0aac77881b9116a3d047d78119050649cc79b878c8557077c18782ff041a073408d87a5076a0ffc1c292fd240a09fc3cb8341246e0b34159418181920bfc106808b00c600540c08109020604340888e5b1d52399c71b84371d8a0ee40d087a10f4a0ae43ea81f5000648dc3b987810a1602720c0c0c9002a060480482ab1cb5431617f820d05aa0acc3eb924b1e3249fa155c2ab218310347fa48bb85fe083403188bb0086045c3cb879d0f1e48dc8f5813b0566089c93f42ab85fe0aac0ce90b71dfe4a8485fd2e91ffd42de02481b91ea20e2c04192e904fe3ffc93f837721631f343edc7ef07650aae17f820d0bb63bfc9748fff05aa0aaa3ecc2ff041a022c031803d022e05643cb879d234e1d548f58785082a09b4273846b08f640422edc2ff041a49bc9068fff059a0aae14182b307164c220c0c0c905fe08340458063002a0aac2ed84370d5242c46ed8ddd1d52399c1dc88cd0fb61e8415c811d05b207d43ec9237240e1e0445792cf030142c617f92a121620bfc95092e9081a4082354c09705fe08340ce81a1261e399c81c804b07720ae43eb92170f8614847d5931100fa4ba40a5827f20420dc401f82d50461176e17f820d0116018c83085db1d520ee40e792830fb64a4415c8e47059a394c3eb87d9246e4c8c92588010f020e1413683f124fe1aa413f8ec906220d022edc2ff2542176c858d2e920f5176e17f820d077223349419291057204543eb924b0bb646ac97483851ede49fc13f929aa0c30bfc106819d03461a8475483b905721f5c90b85212336394a350c6a11f124a6c13f9301233a3f22350c2ff041a0ee415c87d7242e492c290919d0bb73d0494d827f25e649fa155c0c905fe0834045806305561a8421b90611d52399c1dc87a1057207d43ec9237240e1e040c085db1d8d41868308f29081a3c42830c0150092409e1529200a00310347b14e03881a3eaa350c2ab019208343508ea91c6e233494881191ca6391c0ee92268d430aac06482ff041a1a8479483b9119a4a4415c811502323bc43eb91ab1dca01f492583851c051a860de86a09eeb4c0478cc27f24013a1e08c879124e6463c83d48bd85fe08341dc82b90fae492c45e80829c0709fc93f42ab8556380c702cea9081a399a701d2d50a65313610682ff05661f5c92588bd84fe1e7e1c5927e85570aac0ce80c905fe083404580630d423aa471b83b9039e023c15c87d7246e485c3c0852109ce394c03492e68d43032417f820d002a1a8479483b905721f5c90b8521233a3bc2350c2ff041a49bc90682cd05661f5c90b924b233a0ad429092f31f5e0a0c93f42b5a69e3f22155c19d0192005415a82ab1c6e17a6177833885570aac299d225261d0aae0ce82aa886f073c0e290388673067490680ab1cce01440cf8e46856b005418882ff041a022c03182b51d523b2476383b9039e13ec92a42b5802a0c443a682ff0116018c8ce83a105563ca479d8f391de20ee49798c4d09f6) (q (ReplayFast.packedGroup 6 0x1dfe2a085c685db4014145803700e21da43c785e10302419c3b38795269e3eec0f29247061e0224031808f020649bc17688b50a1640ac27381c5102a0c1c1a390550d6e439a2f0c28b006e01c43b487c1033a068c78e81030f8e49bc0559067059a082492c443785b205cc8028e090192005419090cf060a073c145838b25f214dc7dd9067054210dc182828b071614dc83381cf1c120c8408c803700e21d9c3b492ef24061dd413282070bc23c740d1877e8bc30a2c01b80710ed21e3c08c87c705da49bc128819d06e204ea21bcf7b086e3c7401a80710ece1da497792030eea099400785e10eff026c0bf87df013917860d0902b24be4c8a21bc30505160e2c29b906705da497421b453784124a748f9826485b305cc06480151d260b6429b830f1d26042480285e11e3a0a941a083490efe0f7c54a86db0cf91dfe0d181a11ef64a6c81547778a0e11ea2f0c5e10f263a4a2f0c2a51d250b6600a81731d26032416c853785060ce216cc173219e00547498109200a032416c853720ce0a7c86145378716073c182810900ce0224031820904ca1f348f591a70f0e14842738fbb081a40ac0ee92de85b305cc86780c9002a0e2c802831121ce0b6419c4437881a40aa19cd2e920cd0b660e783050112018c104826523d61e1c27d90e4830304649394173819200540c08173067210dc77f828b05b111b6088929e85b300d46f78ded07c60bfc10680710ece480c929927f05720acc1ab83bf05b24d1221bc28b067210dc2368767253a01c47ff803724de06fc7a8446d83860c3c235c2ff1e6d10de081808f061e10dc3b3929d1ffe0a84938443785fe022c031920310e649fc273838f0a163e9a19cc28b067207440e2905708da0ce40e8843722ea22d48484467916a423a21bc1c3061e0bfc969929c86730a2c19c830f05fe022c0318537086e033c0888467006a00dc79a8ee526323ce43b384ed10e5119e17f92d300e110de10682ff08ce0acc166830f086e1d9c23581e51e6d085610a837888d70b342358fb71ee910de0388437007600d401b8f2f1dca0a84321838104a514de19c846d861e0bfc08681df1e6e1d9c0388035006e4bd43bb8ee488d70bfc045803905aa3bc4788811b08d910de94e8071006a3c5219cc33905160c3c047810305fe018c04584370ece21cc273850b041a494c15982cd05720ed4901879524fe0e1429b846b0f7614ca235c30f08d60ffa29bd2f91f55142e03481e501cd11ae0df91e2886f0a2c94e8103061e11ac938808f086d11ae1508103011e0c3c21bcf7500d207943ea4339861e0bfc0ef84370ece3cdc1428338886f077c081808f061e4a7419c87a109ce039c034841f916a3dd219cc10305fe0834045806304fe49c41a08349059a1b7c36d82b3211e1dfc8494173830205cc064833920120a2c77f803500e21d9c901879e86734024860900905fe0834145838b24fe1f248f592370ede0acc03882cd006e49747a841738302032417f808b00c600540b98103021a044421b83391e5244a401a828b00e21d9c43984ed22550ce621b82ff041a0ee415c828b08cd05ce0c080c9051605ca0dcc771107a148a0bbcf1525063dba0b9c18101920bfc106808b00c6005419c841f039e10dc0dc8f29006a01c43b387692406494c3ba878f24fe0ae4159838502e605dc16a9323013a1d4483d8f890986105409e855f08724cdc88a41b9839e10dc17f820d037249747c48119006e01c43b3876924a61e3c15c817324e622d483d441f802a03240c0833905fe0834045806308d6119c15c873307720eec7098f29006a01c43b387690eda480c43987750f1e1ef493f923509ce0e1438d841f1f124c8c81c81a1013a07d426185fb0a1644a436f8536883f4bbc20f446785fe022c03187d7246e491c925878100e201e491a84e7007600d42338f2f23063cc2235c0150192060419c82ff08d606e42f090390f7648a47c447bb823200dc0cf80710ece1da4901878f268e49fa2f0c08f00d20bfc045806303ba49747c4803700e21d9c43984e701ce0c4489684fb225511ae17f820d0116018c1dc8e9d057206743eb923724de491c9258781253a01c403c923509ce00ec23390852306422a20fc11903461d440bf809d027a187c23585490872107a19cc2ff041a17847e483b91d3a0ae40ce87d7248e4a740388faf006a0ce22f0c2ff25f10ce69378ef083730b3417692b120f506060648015030206e472d85e106723e9c0f28109061e0bfc10682a506820b3415987d7249649fc1c283d707fd1ede35d87468673178419c4773871e05622f0c283217d0ce619c81d520310ce617f808b00c60ce43b98ff5071e49fc3e691eb234e1ef43c3815d03ea178480c47738212019c18782ff03be1e8427380e7011e3bfc950838f1ffe1f6414f929b1ea10ce6084830f05fe08340ce83391dfe1edc0ef8ff5034a3d4402587728f6f067419c8eff0212019c18782ff041a1e8427380e700321dce1c7927f218a1f247ff9237053e463a19cc2ff041a483416687cf056506e618782ff041a022c03181b9019e042408681111cce3b140e2833904fe4c6c3c08787246e219415c82b3076a0b3420283430e721b2c36d932a8673071498d87a083730c3c17f820d0116018c0dc87731cce071419c827f06820d2416686db0dbe0acc7648ec50eff) (ReplayFast.packedGroup 6 0x1f604d80490192005403e828b061e023c07b80f3041a02d405c80e900c602847b19053023200dc98f81e50f3222e482c904b0c9648d445287c9059a1d5420b904500aa4af2050c30f011e03dc10680b7017203a40ef8f370ece1e343df80a1023200dc03b80ff030607ec0ce90550f4a107c1da879907fe0e743a34183861e077c05c8f3702321e340c1819d24e5060e0ef80e903f503fe08c846703020ddc2f6819d027e08d41668441015601548a040a183be0c3c0478f9d116a22e49808f6f1f2e3d0401c879900ee3e7c243864b1f22229402a82d280fb026c02480f701e6032410680b5016e02e4031801500fa40e47b190530772046401b82b90f4a1f5c0ce924724961d64937841520420a1403b923508ca4c2c825407d80920324145809b009203dc05a80b901d2032403e80a1015f06f48cd40a18142046401b80af26023f22057c20d00c60ee415c87d7248e485c925875900ee148491a841508ca4c2c7eb40a19f1207d47a0407d841a17848944049813602e4064801500fa396c0509009061e012477f80f101da40547fa813d01fe48847a8404982ee0284804804901723d440f681831fea03ec80a80a12012401c7ff8f510086023c18780b901d217b4166920d015e06742858fa7071e22ea0f6d0071ffe010c1418fc0814307b40508eff01da3fd494d92e91ffe0b5462641ed81723d440508eff01e2405407f828323ce3ffa07fd0f7217d028686090b70bb501f604d80c9002a01f418780a1055603fc71b80f11d8a04f405082ab01fe03a471b80ed1cce077c0788ec5061e08349808e5326460e140fd927f20aa492c39c81ec81ff012c07f42d98a9615da155c0a1061e03a40bb82ab05b20a0c7628e7901f622d473342ab80a2023c18780e92602394c0f282ab1cce03ec762879911723b2475e82ed8c964cd445242ab83ca489a0c1c0e91e3105de177910481430c3c10680b7017205dc0508e47264e38dc08c80f101da1e947628e67076a077c1ff8405070a1ce40f6924b24fe04f613f846c8143083405a80b70172018c050930f0f2604643d28733077604f4974818301da379478a8043030217b43c682d725de480c3a8817f24fe48d42a4871b0c3e45c20c1cf1121ee408209ec13d030603b41418a0483070a0c996413d827a03b407d8f34827b3c44078905281430c3c10680bb017203a40ef80a1233a4ba482a873907be0f648c5834107fe1b2c13f838524fe1f243e8923710060acc356813d1e760b54849413d8d621adc486850a81430c3c10680b5017203a4031818304fe0d0416682b30fae4a343c892170ef614cc08c82ed01e2068c01e82ab027a1d640508fdf087246047e942eda69e3bc20c1c1df017203a497a92d905563d0487b92e91f5d05de187820d017602dc05c80e9011e05dc6ed8ddd1c8e04640c184371cce1e9407d83bb1d8a0b649808e5303ca1e6445c8ec91d8e3af43259235114a1f243e891ff1036200c0bf86ab0d5e17ac2e1868f0e7611d420e917085b309fc14192971cf107b605d80b901d21f5c44982b3059a0d1c36586dd2655060e18781df116a39e41418f3726021e347298757030102be024830f015e149c1a34177809203a4813407d813603240bb818303da0b643de807d1c6e03b473342d983da05dc04d82ed1c0901f610680b901d20ee494882b90fae492c3cf827f00fa380a0f6c177002a032404d80b9213a3aa416c876b077204840ee932302d21c9c1d1835d06ca0ec44ee418382ee04d4064809b017203a400a81830d521a840f68f108d430054064809b017205dc0ce926f05da39e4141876a85db03a402891928307067483086a11c6e0bb43b541778192083404d80b5017203a400a817703061dd43e387cf1f1240e408c80fb22524ba483d82830092083403180430bda49cc166878d015e1d4426d8415222a45fc20b911e8f9f0834466811920011f1e3c98119119a1ef679480ed20711e4e7b180ed1dc91dd6064820d002a026c07480b902ee060c3c992e90f7a1dd408c88cd050641ea3dec7bb1f123ca487b907a8f7708342f04793841a012445e8f891d0e1f5c98982b283073aa49158e4682ef06740c18177261e49bc3ba819f220d1dd61418f6e82ef060c13f819d041a41841768e371e52020c141804d02ed0bb613f926f24ee0a0c73c42d9841a3aa472983b90a4249a415c41838ed60b64974818285b308342f082ec83071dac0ce90610306467416c476b841a3aa42f0c3b907164c2415c42d99eea0b6497a8043241a0b342f644379c8e067c73342ed9f12067c81c42d99d52394c0fac39325f9060e3508e4682e71adc3a3409b82e6005406482d9086e060c7bd900505160bb478e803500e21d9c3ca934f1f7617843b4877501360b343b687bd0f7640ac0e281f50f2604443b547938ece20941878793068e00a406c86cb0db61b7c23d90e721c2436c18384ef0c961aaa3ddc1e5061e0434991834703f60e7482a86db0e8d0bb60c18f7b037e0bb23c9c1c50112018c3b3876d248e1e543de934f03ea3eec28584e7102a0c1c87387990ed7438430090e48bc340140ce82ed1e3a0684854902a85db0a2c80281030f8e1daa0c1c28b07c640141908119006e01c43b3876925de1dd43c785e1030204ec09e837505da3c7404d809d0d2a0b743ee87f1238e0ef40be818303a2))) (q (ReplayFast.packedGroup 6 0x3e2e7c581a31e553c2e8138f5d03463c2a77ccef91fdd418629c84e0a0b317742e45057a01640f40d08f2aa0ab025404892fe9e0306940cf8f00a097025404784e0a08b1d944545039914a1592815c6b10dc13d2e43b88910dde18d277ccf4b034a3be2813c19f03423b7a810c313042e09da80cd1f502b1405e186820f052a09da5a8cb5716a210fc5a050158dd21bd42c650118e5a1a243528891119e3f02077c689055a03ba807c21d043e1c22804c08b05ee1e1a803c20f052e09da802c06304121d42800c4f50836192c23a4fff82363cda7face5b09813f8604684f310e53f7e18281d710293f5e142820904613f4e2fe85f69f93078c1e881929f831c4c3a04fb9821a3ede0ef80e69f5f141c23f4fab8dbe13fc29a4fa786160b8c7cfc21105853d060ef8f409f2f1a2c76447d98aa61f627c4c61b0c713dee02d850c9eeb131c2628ee086730ce42374f6f8a0e1d1a7b1c10f02023b9a20ec4eb091610742394f51885a11ea3bcd2070ef202727a0c30f07fd3cee43888b29e73024c18a80e6822f045c08d8ed29e6f018490a4f3580b600c2798c2f704160b3c1594f2f81ca034c13b801d24013ca60f0812902dd38262818e089e33078c1e8831507fd0d2e1e891bc86870d2c06883429e230ab434d90d49dff14d43094ef1871a3ee2764c6190c693b1e29f85af0acd3af63288ea9910221d2733c53f1ccd3a762f187431d0f181c73cc87111a9399e2d787430ace210c4684e5b8aa617420aac1230325053e0aa801b029d394e2a685769c8f0c5c1734e138b723792706c70b1151382e2de8de49c1310a423d4e059bda15da230c8791119116622c801f08c1380e45487650dad37e638f872a9bdf15e46f6c6ff0e5537962a685788bc31a142f04ddd908221dc31986f50ac9376e2a6857a991b1534228857a989b1c9c2d54a058e4e0e92337c8a9111e19ba466c54b0af122f61ae8382917712d42ea48b988a2191245ac567114b211c45948938c4219e23efc4b50b9d1f7643586048fb3062c2e841ab8f6606aa3ebc54110ae210c2b347d5862a10123e7c1470af51f1e312862300611ef62a685ce8f771bfc2e747a58ef6184a3cbc6b90d6e039c3bd87938a5e184a3c8c6b901cd1e3e2de860e8ef707e40fb80e68eeb04e40d5476b8e3a1d1a3abc6c30e770c74354c71d0e951a8621a84dc878722bc1a887f10785187e1a883c28bc3023404585e08bdb07c40d445e18c3619ba2edc5050d85172e2a085ca8b87018c40c922d23d6205400582668ac7023427a88728a93023c08080e68a67006c12845218ca2119e443878a815b0154056446587720fc221cc4bd0982108c2724437839a07440e78fcc883f11c420ed2db00e90e46030858b117e46a40af4339a5b601ca176c2ed2202124c87a42ed890e123487d42d386221b7415ac5010d850aae09491aa853f07840948192846b0a8494a41f5871a05620f6c6db068d06f6097835f0325060e084804f204d06060e9839302b105f62a985ce82ef048c0ed81af032504f60c981970262173a09dc76700e903fe0448063060a073c8f640f18c524c5a064c0c909da13dc8a440c9a2ae13ac8a540b7861e0d1a057c7250e8d028608681fa813710b4215870880fb206c237404987ba0532021c08b06020ee492a4015802a032404d80e9017201240218e9301e603dc075902b21c23c747068c8d00fa0c3c36f90fc80fb0a141048f7b219e0ddc1c590b104c9010e024809b016a02dc05c80c9002a01f4815804301da05dc78e4043a05640147048e0b00c63dec9748119033e419c104804303021e3497792030ea249f40bf85490506082413282670c3e0d5c1c58391265e0ef203ed2210192026c024807d1e3a03c487080af200a02dc05c80151ef6068c050830f03be0ce408c820903021e34977920302fa4b4413240af850637e2050c049200a01f478e8f7b034600f404d80f121c202e407480c9002a02847dd81dd233a080c97492e30c1a419c86b90e30afa0ddc1ee85628143433c08c83930a421e5c3ce878f23d604ec1328371040e0824833829f009a0bac128407da4420054064809b009201f480280b91ef602bc803906700860ddc0de8209233a48347dd82cd01424d3a03ec28300fa419a057d0cf07163dec057819d25d2419c104818104ca480c3c640afa33a49bc9068fbb20ce0b34290820900860ddc050c2310f8a1e7203ec1bd24dd012604d80b7017203a40648015009203cc07b80eb00fa3fd480a8eff014238347a840a18516023c01b80a1061e077c45c8f3720221d9c03b8487091a403c80b86df09b6183429840a1a01202840578fa681430e4c08b927f0f36056203ec09b009203ac07b80f3017602dc05c80e90192005403e8f111e6a028407f8f29061e0a2c0ef92f502424c8c0b4838503f6080c2bf927f20aa17ec3e687391e72218c2fb40ff841a0ee415c87d7242e492c2908ef126460e14145927e81430284794830f027a3b9408c80a11e52077c187820d1e6e1e343d3819d0f4a49cc1da8f1507fe0e1493f87c9246e442c15940a185161eea03ec09b009203dc07980e901920054047807d00a20a2c050830f1c1a414c98f81e50f3222e482c82ed2095028603e809b009203cc064820d017202842f090388143083492e82cd05661f5c90b924b24fe0e1499192f30569) (q (ReplayFast.packedGroup 6 0xa0c1325175841a45d298cc4431f114c5e98b93190d1a1a2c6aa5319a62e373c3488d5ea62f1a0c34386851aad3e2e7c5900aa62729dc988ca3d0886293295ad30f256a34fa987c69f0d3634ea984cbff1a0a04e456c4b3f8886110459f52af806a4aba982c68b0c7642dc369530184120c1413242058096081297fca99153a110c54d52fd85420b8c321821104a94bd62a685d0a5e710848bc44a58832131425251bb842e46ea957c0eb255d4bc60838084a5df03cc03852ed880a02bc1ff52e78c4e12cc33c4fe3821a3f8c0fd46c1841e09f235fc6bf01ca1b0275ec6191f2e1a7c75e52db8dfa1c0c14d91d725b30c3413b52d78f821f2296ac05501554b4e0279192a5a3042492f52cf810a020c069801f09014af63488632a463192c91852bb89063b3295cc5410ac91ee6420886b0c1500f601e87b8a02b082480a4f3b9e76182a173c3c505cd0ac6158928d20114ade1c28f18a563157438452a183aa162c0ad529f888216c489d529781b600840d983c703251ee60d287b89cd31c0c2bd4e639cc639a42418e64a52b037406682e5068d39562418e54a49349240385167855a459a948c69f0c9d4a0e34f83ed1f8149f61ec8194a4e31c1c38085aaa4b307c4305523581ea0a2417c88731e6e1d9c0018070a2b7083412d50c785fe48d229bc2850a6d42f62428e9aa14700fc04f501585024962762c821093938e676284c91c713ffe80a864e9fcb410c24590469fbb492494e4fb38c361a1431a4f238c3218ca77ec3052575396672c8ff303463c3a72cc1a5033e3bf22c6c6f90dda163271ec79502b138ee25a86789c5b07347ff4e2b9c5638f471481a11c7538ae7158e2d03463962715c1a5033e38aa722c22d0d2618ea00bc0171c8a2384947891d11d923861d788e0883f004c002841e9d1b0a2c73b4e578a7e4742722c65d124223d2721c48b09223e3a4a9ce450906390a490c9050a2e243a48fc53f0ac9247639092908b4f1c7c2d343ab87c60eaa2d3c06d00d2152c2d34017802e01b4035806900ce168c48e8ecf1cae3a34761838f0b0a473c4a8491d802e1cac00b806900da168c06f80cd0e421c74791891d0cba14e48ad8fe512a52476490891f123a24942348fdc9e47037c066806b05160a4c8638f2321450ea60a683dd02a1057e136879b02bd005e4858729250616b403580690046005c85e85b9120a244c47a88fb0e261814434916d0fd21cfc1f1869f0752243c476865d0cae2384483845f04c211041c68fb2a17b242c941806d00d6019c8ad865d24e2431c74690bd0dbe428c149927ca4e34a0c485915b0cba4a5436f929724e2238294ac06d00ce3b348a7828b24f9456e06f80dd019a01b403585390d8e431c8a7864b22b53f9603580691fc93f76036806b00d23f741c790bc9c2b1fa470a88d4a5074a0c94a91d901be0334036865d0a72453c94cc90b252f23d423488fea50716b494192958e3a4a3c94888e1075e23b2948c06b00d20d741d3528f91d20ec447052838cba196c47a890f120a241c93488faa4fb2484234891ea4eb095c939c3db04a949c60368067050e0a2c74d5269a1c21f72428c71910a24742930c53f23a2181442588689fcb431c1c78fe4a4bf0a9404248178eda205c245846f000e01ca92cc2f904b51d4e3a98266a4ab1c0c3838220a49b0b2c1eb82c4a47f105c242846ea4770824918c30704cd48ae28e9229a66220ea913c04f010548564078828a417469423d51ef884612e28f6c119034605fa8f1c7250e9146ae2e28184a33b073408d815ea33701840ea8786a31f15548c0c4310e1145fe06680cb08460164018517585fe09b28abc05908b9452e0e9815ea29312b40be514188ae015c322512d8a0a19c421884baa25716dc307854b0b4246142bb51299152223c335511f82e20efa885c9eb132e04e4523510780d205a401280e6a20b01ac13b802701cd44062a590fd8e4e1c2287bc44121cf186c31950e58aa6173c70485aaa1c7077c79c50e18d1616d486bc4411bb9158637a85610c71391e31087f91c8e19e2867c4b509c5432630c86910c66133441a887ca18b1a5404c90c3915220cc26945c78bba171a44bd23f112d430634c861d0cd542fe02a80b2a16f21e445050b1871e42b2854c70d06ae0fbc077509d8a261b4284ac6190e1645c2849cf3b0c0d42462df872aa11f16ec6fc5085a2da1d0249cc09501261fe40478029003224e2785c3ef1e213c1e3da8eef908e15924b8c69512e124e622f84e2926b025404986910d0e24d43fc893892373c1c78583b91235251e2db88cc92473d540d08ed6835706ac39b491b811e02447778f0a844f246c113822d1245246e48d8229128d3d6604a808f0a5213827a4c0950122174a783c0931e923c1c0d081a31eb13c1e7a4808f01263b6c0cf8f0692e3025404986890d2625c27fec5410acd3cf604a80911e7923f646f88eb027223f27ddc2ad0942433c7dd839321293fee3f688489f4b023c04980911de63fec1688ffc9e7b15342ea4eefa10a0e4c79e8fa5034a3bba845c03500e1421604780911fd23d1c0d28ef4a0f722a43b286d08fef223c3fb5027914622a27f5c8a910f618ca7a4c08f0126024477b8feb034a3d227f7c88f0cd925ce46587408dab22a43b286d492e325cc3fc897081df1ccc0774f0b811e024477ccf0b1df1) (ReplayFast.packedGroup 6 0x134421f8d08842b0f5ca0981ab07ae0852573c0530165085624f8ae70e1e0854387849f28121cbc576c8a9111e50445d58ae9a82a35c2573cc1d15333054385894b0d4a305a10acbb1282a35da0d5c3d907ae06ac5db821515d22c645508a9928262c3254cc72d0d2a08b4221870d101a21e431c8619162508561eb941307ae0f640d58a990e5e1c349ff88a9111e127c5738215162250445854ae78e5e4ffc454888f093e2bb4a088ae695334ffc3868a99153a4bfca074bb78e1a127c9ae8aa9156a2acc3438c0b1561085622186870e1a22cc406866f106a21e426882d5263106ae1eb941307ae06aca0c940b02721c349f2849f176e085404c86f31ba21cb4459883527ea1342379c70d045a110c3f584d106f220cc37988a8842b502c6aa821506ca1c848e984bb230310bc8c04bb7a8161c345d08bd317be110c39688b3108e15b42b585ad0a7a14fc9dd8bb6a8331c3424f935d181a2db434a8099116620d4268843d180506ae1eb94130355302e454888f282106ae60583d703552e7e32e8b6283572e7c3979409283202640d581710ba210bc25d91d381a6474aa0cc70d0e5e5024454888f093e5064a0894151aa550666ac9415845a25ea5cfc70d0e5e5024454888f093e2e7c5d28bd728222f425d2c70d28292e7e39794091152223c24f8ba528222e7aa04c6852811505e34294158886503a605c3d71816504ea02937b09755016017801f28094dee07280d326f619641a054118c3a1a94335540f8c361cbc406940390f24af2605c3d728061cbc24f940f0c36500c397870d101a21e46058c0f88864af2605cc0b181d503e386849f18122da404c88b3106a134421e8bfe9ac321e498c421597423584636822d0e5a0d3c10a540d8fda0de2a05d40b0d261a445d0540b97a61a546aa54098d121a1c5ce51d381ca474c9bd54078e1a2db461b8c0d0d2a110c04c88b3106a1342a02c4310846191432c8250a80350041bc54038d0e1a1460454018df215aa9ffc6870d0a2b92605cc0918164ff6352894aa7f710c431553f989764dee27e937aa7ef156c0c885d0a7eb10f469a53f389fa12ea3f5c7eb0fda211c39b86f10ad54fc61fa93ef8e4a1d2a452c8a50ad94fb609c88b4a7d714fc45a53e98886247a9f3c5e321254f96214850309754f8e8979123090644629f0c1f11ad94f7e34b894a92f71cbc30d868512eb467c31a494b8e5e186c342912892331b643a347758112021c4bd894b123225d43ba85caa7bb135427e85770a9e153426053db8e461c229ecc1f114d14f5e27e860ea7ab176484953d38e2a17ac91953d1898213f42725355812a00c40a59354a79f038c20353cd83e2266a6c2c5e31b094f2e00f842327911f3e22987cea79315ec091814aa78f04e48b153c583c610129e1c71922e11f7642a87dca77f00b400f81508047008c9df53c18aaa00c23a0c71707da1d029dfc0df09814ef621884c0a7771c7c2d053b98ad64ede423887ca76b141418b82cb005e13028e4c1e1025206528b1d16323923b1a9d9c10f0a714ec62208d42a75f16b42d053ad8c321a2c7f553ab8b6a1f5e3eb85c6a75322942b553a78a2e3cea9d2d1730b8d4e8e44f86d0a72f17ac9cb53a18e261a7c39f539f9f2e1b4c1408650a73b171c6915395a72a35fa9cdc11106914e663458e02a72f11a48aa53958d3e35e29c9c69b0d4a34f29c8c30525ed4e3e34d86a51b7d4e3634d86a51af54e2e09c899ea31f10bc016871f0b56463c1b281668b8f15042e35389a3321c221b6c03106da4e1e2ab8708a70b1c740b94d8f8bd6363a9c1c121074d4e062ab816318994dfe02d845ea6fb0eb463a4c79875a31e23d5d1c710d110e629484388eeb1eac3ba537b8a0a1b825b0c3b116c146368c68412a6f30ec45ac537781c2080a6bec6991af94dd6234864ea6e71c643af53618d064d829b8c44123654c3e9878d408f7316bc09c81f10f723b1a9b7c5ad0e554db61268644a6d71a7c7e0536983b6039a9b3c45509c92d761d88b5ca6cb07c479d536383e2069a9b0c5171c054d7e10b831305953d767ad840b1eb93e8e2da85af144519be39786850cdd3e867b38fa10c023e8a337c61b0cdd0f0e39983c283571c3409c81aa8d8b0c5c362535d8e5a1cbc621524981e64922915c0f72455010e0e78042a5f30a2c97c403d81da00f2948c7132521205e07b8816a5ef0a2c97b50c9887e43227efc0631fbd3f4e2768fd2883b03dc20e439183aa0e42232c30108c94bee17c92faa44b042c91253198d0a4c629adc03700e146ae0e891aaa1ef1a1487b4fd780723f5a7d5c1111f553ee61878fb8846b044411a41f583a607d2464c4f51191231e27888c6918b075c46248c18606230245fc065117d4bf602d92fc894b13a4252535983ba05a27c4c6851f1144ae391912aa1831a0c860516f863609f286ec3ed113122b607588ac85cf0c5417345a78b72169a49ac69512694366189916e9d2b437486c84871d294d5e25e84bb0a9a4d56211857aa6a7192c20f53518316174a9a5c5150c094d26387873311514d1e0c592f4a6770d941d153378b7a1caa99ac89f0da54cc611486931d914cb6186827aa65709ec18d830d0dc14c76080931ca653083c13c53278d1618ca990d1f500e54c7e38383a6a3bf0a548ef47538a0a0c5c33a86c2883f107c3a9531b8412))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c5b04aa98e16127c9fe8c1c953f1c3c3978aed15ed1fae352941123d23f023bac3650e421c2221cc3d728090fde1b283d286ab50448f487ea86a706ac5cc8a9f06aa4fc40d58023235a025424f86a9270a10e41fb83f9098212f4073918f005e00b400f841508460f5c1ec87750a5a09640a98b19161a2da43988aa902720d4c5b54b69875a322a586cda91b6e365c9e38b0c96332dec5f54b098d26224221cc1ab08712c0e22090f715433bbc43e4a9f953e06ac5cc4a9f86aa4fc424f83d70e3a1d1c34b8b690e1a252c397870d16ee1a2445788890cd60eb430e8c988b8f13042118023012a1d341fb83f901ce14b4370810309c90d560d5835508731bcc1eb843886ab06ac5cc81ab153e0d5424f83d716320f64396870d16122c0c5508b0d0b8e1a4c8b94b1987b22c625cfc443088233ea583c5b50882159254fc35503560f5c41a8a9f0de610e254fc49f07b22a7c397870d160e2c445808b9f15391bce27e86f297330f5c41a47eb8d4a1c4c39f47558a822a921aac1ab07ae20d41aa46f38a5212f21aac19d0de6127c0d5877507ae1c343f5813917321cb48e984c1097a00bc016801f084609640a983550a522d7c5d28693045a22bc7b591c708824e746964355a3a6130421184150e5a04e48d6849f08722d7c5d283538e1a1a4c116880d1ee23db47b58f732382210c2768065088a0de437c835506a6159c3aa8581102648fa5d2c13917822f2c9d58b948873474c21c84bc97331c346d88dd117be1cc41168693101a470442193b128011fae386849f18564d746218c3716da1fac34988af238e171c5d68c308de70f5c0d5883515d20f5c37981ab17322eb45db44398c26474c2608ba508712ede09c870d093e2edc4a586a5282a127c5c98bc927562efa5dbc72f0e1a127c5db8689115e2224a088da71b6a4eac6994bb7977a2f1c9d58b90973f1a249d24b9995d20f5c379813903562e645cf8bada3a62eb25ccc70d0e5e1a14406887912f643dc1168b98973f1cbc38691ad093e36b45eb8dbb23a615043449163098220346cd842f10861c7c9d78566965b04040554ae983562e7a379c1ab173e0f5c397870d093e2ba440688af1086471c41a8b2d093e1cbc3794bad898210e42948613174b007c98e4b9f897a2d9e1eb91d2965b06746148c3b0a82171c61685290c1e16b4885856695d32ba441ad40526f613023f5d35d280d13462f1873e83570f5c26893f1165a1a5c0d588350fd631e49f883ad093e2dd463b8c7118ae1a2430e871908d219ac446c88d110a193a59bc5d1165f1bfc3a5483583561344596869727e20f5c24f8b671832305c5f186890c3a1c6c335888d110a2fdc3f59375182106ae32b81aa8fd71c8c72d8261878e1d2a0d5c4d107b24fc40d5826115522aca130cb2d0d2e0f649f8849f04c21c344a583ad15810986557870d093e252a0d5c4d103560f5c130849f166e4fc441a871d02722e7c5b5822d075a1c346508619165e1fac2208c62973f1a4c5b54835a7e220d259bcb2d0d2e4fc4386894b07620eb432e8b36965b1d343a386ff078e1742130d3f1095a12c45b48b6d17d630f438e86a90e8e0fdc1e38e5b0902308c32e86db165a09ec601832904c211a484d4b7b8cba0ebc5964b698e1a127c38e87470d2e2ba45b0c94b17592ba6342868916d12a6630e86a526e9134632b84d107ae127c5b08a9915d219749bc4ae98e1e1cb45b786891152223ca088ae896df2ea44a586a517552a6654c8c1896c330746c08af7976235dc55ac70f2829134632b84d0956338242d04aa58e1a40e254fcab1153e08b4386897a953f1c34552894b0d4a2a7a558c70d156a252c3528ab089a30f5c2688af716c12dae1d68b7a96c319741d889b8964b19741d88b2496bf19745b04b2f86f21be439585ad0ace4edc31a4af787ae2bdc2684b238a52184a57bcaf70e5e1c34342880d10f2505432e83b121ee2c8257bc72f0e1a127c57b86891152223c1d88b9f282219745af4af78cba0ec459144d18e1a4d742688b6d186e1a4c40688791086300c22091b31846154c38f8e5b07921c2430b8632958b14a430744d1a6ba127c26886f38d0a1c344a5880d10f21bca55dc1f113d11bce3798abb0d4a43dc6004abb98824cc432e8b2e8de72dac5b744d18e1a127c61d8b690d1222a44479411186908560f885ed05a2104a0d5c3d70356504c26893f10de631e4387849f15761c3c10a4abba8121cbc24f8af71ae120c634b91288de70f5c0d5941309a2127c60c8c150e160852268c3d703560f649f884d10de620c4554c3ad158920c624f93f107b250244188ba5075a2aea418c72f0e1a2bdc58546f38e1a0f645548ab3282e2aba268c1ab27e20f5c41884d1281604e424f8835176e0eb45bd80990de52ede1d68c6c906b0eb464d44d187ae06ac41893f1093e5024397870d116620d410a84d095371a5c3b544d195362ddc04c84d1087a0eb462f4b77875a2dda54dc3ad18d520c624f8a9b181a2db4a058c37187a110c04c861909a2500c4184a9b893e50243868a9b174a2eb63978c3515ef1874454871d111e1d1c34b866a9537302410ac71d27be1d1a0d5c3d907ae06ac10a8afb0e5a2aac3878af715361a2424f88a9111e504457a421587ae504c1eb81ab042a2eb46a680991b02306424f8d730d2a1cb438788b3106a) (ReplayFast.packedGroup 6 0x47a2092c125024e1c22907c0d301c6080a8f4c3690745474e0ef8404a383080c0e04043841a010a8d6c3eb26d5463e03480db080a0e828b9c55b0ba1458e5278a310b6229728abc5590975451634d91b49fab3f545254c3193f20eb44f14c1198623042894c44111192f762a08bdca12316c44f24fd594b216c45164e4f9faa393c2458fd0a10b03440678406a0ff108423e50618c3619aa1d5c715075541662a3875ea0771a649ba5039875a31ea60ecc1d075a31f25eecbdd115d1cfe38a8eef0e7d409e1f688cb26d53fbe8f88f969f83110c2208cf48f2f1e5c3a34fad8d3225ea7b9c52b0a4a039a1d5c84b22da151c2f5858f0fd2055c1d54f71889615ea7b6c54b0af6016c22e8f6b805e0952777d2670b1d172637c85c89d0f08e4123803092f71a4c3858891115e25ec44f88890da60b3c6cb42b185ee0ac2620c70b0e5e3102709d085113917ce3c288630be52e969c78ba51b8d2da622185af16d135862da8d609bcb208c43e4ddd9d0e1fa26dac05725c9169e2d386830d121a145ea4d898bba178c6c44db18bba178c5284dad875a0ec44d24da9875a28226cbc61b0cd91d8e3528762911b1cbc4464d958452268a6c6c4412571361622087549ac3145c9344bd188822f426afd0e12745328618b91ca991722a430d8fee98f31c748484c71875a27ea636c3ad13f9318e25685d298bb14148c084c0988700bc2ae4bd197a22e62620cd61101930f66ee881d093930de43e8823093930c61d68c70985f5024a054c2b81361202611c70b12f5306622192b9276e18ea606c5130999302e028815097a72f4c5104bdb97b6289a403c765100d15562aa917697832f043024c098aaa4f6a201c49f08051b5619786d498070cac3694beb8aaa1c225f2c40d24652f7e197902697bb471c2e44bdb8b62294a5e9c5b314812ace28a8ab297a3215c42192b89797178c9d04bc190e2229a5dfc3e30d512ede21e8aa48e831a6c3a04bb5865e1b4a5d6c88111392e9634c8dc097431a5c3a34b998a8217225bdc01d005e116a5bbc54120b102a6054936696df145c1958e0296db0cbc7014b6b811e025406580d920c12da629f8aa496cf14b42704b6382d20e823eed20f0bb21f7225ec4bd16c314143b54b5f8c3a1a64336460393be16cc4f245ff8bfe44c4301903e8bff17fc2fe903a96bb40f4897860122692c9628b916895fb4f442714af7875a27fa561c42309752afe1b586250e1119be33786870d121a0c5d14ab38a222e5a554c54b0b7215da4bfc2cf0da5094610982508eab1cc43aa44cf8132133a4bece45216e45a24bbd0830b163eb241ac469252119be3378d5f0d2a2f72379c423097d19be346868f1741171e2a589768b4f169c347868b17a5169e6e7869317b910e602880aa835745148a784871d99008e0d5802284c307c430341ab8356153413085bd1c16183c2bb93dd087220d2130c1ab0a9a17440b8934704c2195c1eb83c70d52169c5598c3116da30dc9ae8c4303e21a4c38588b30f624d8c09a8de51c2616b49f38c228b4f06ac9a382610cae266c2a685d1078e1aa41eb81710b4e171c5af86931649171e3878a830e5a22cc3d893630b8e1c3c39688b30f6207c49b19093026a178c7098a588b4f19745ae443989fa10e425d4261835609842de860f09fa4f7437984bb0a9a108c2bb426184c2008e01181aa86ab17746c2402380460f645b384c1005e00b400f842f26a909860d5854d0ba20d5438e826086ab06ac9a3854d0ba24f2c1aa8b6709750d560d593470a9a0f5c32b83550d0a1a245548bd7178e07c45e38b911c122f444bb8bb30bc611a40ff904e86ab06ac2d3854d0cae1cbc24f8e0912ee19bc21a83550e1622368cf90e686ab30ec6168c3506aa307a337c1ab0a9a38244bb85a7268e174432b83c707ae1cbc24f93c90af615dc00e835300a216b49fd84e50eea1424337870b111a27cc9b2897f07da2afa446cc3317ca25f4617466f98762bdc1f68be68b4f06ac387872f0e6e1ecc454888f101a21e444888cf10d64d1c2a685d10cae0f5c9fb8e0912ee2d8437e87210b4e186c33784350c6519be24f870f129619bc390854d0e5e1cdc3d988a9111e2244435880502e24f242bd857700a216b42728509111a181456194110bc61cf45da821515f92b0e3879365133d169e1e583c907ae4f2c04a849f0b4e2b0c5b184d508a600c432e8253265608825b1c171279215ec2bb8051026a16b427285090c0a2d8ca0885e31b292d8e9b18b1096c30f241e3849f0e124fec10d801d279210d432e90e715864cec5b094111b2a32641f6874296c32d8c1d78c9e958736eca088db492ff1fac57e8bdb0bc641fa4bec3ed0fd525de2dc93ba8b4f169c00b897f12fa178c4bb4abf95860d5455f488d96320eb46488c7f111a317258cc3ad192d0d562f18354961b014408180aa95ef30ec3f58c3495db03949e74ae98bd63632446c7150c361a94a08846911192a7e2a68a9e95531a143448a9c953f15dc6f288358846455a2e3c5ad026a37921a9c54d00b6015c2bd41ab86a6171c60c81ab07ae474c260842f08621dd463c45c783560f5c41a8aa907ae2ba41a981ab23a6130421784310eea127c2e386970e1e252c9be45c7a3a6171c57b870f093e2dbc3448a9e95530d4c57481ab07ae474c60a86850e16127c60b8aa90b8e)) (q (ReplayFast.packedGroup 6 0x117a737ce311cde0b6c74754bf805e00b41b74e6988a239a445c54bd8ab2173aa5dc093012a1fe29b6c45726d952e6312823d117152de2d69190a5034a0445654b593b627e409c8986a3e30824142826889af135c08284fd0a69136e8f88632815b136c05654b384fa0a9aa58c6191fd52236342888ca95f059c97fc02b04f936c66d892ff14e152b638b872d07de25caa55c3b113d152a61ca8708a94f0ff40b454a587460e9c0f2938f220205a2a51d00f05894d0e00e9342a9430144059549f892243eaa4ec4510aed503ea0780309ddf017c03080651ca11fa638a8eef0fd1485620c84a7242a11224a3c9470b6e526e02c8576a38b247c29f91c4a9330fbc1ab83bca92f1c3438789e2a92b1b6c3a954938246049c2e854918d3e1c4c8da548f8a52137277ac1a5033e3bd298ec6ff26394d4e27c9352a91b1d2c35f548b862e0b2aa44c4ff08fd4af621f92bc9fe3183c08786109e1b1c344484efb9df6068c0cf8f0c9df73bec0d28ff09e9f3d3c7714f479e8e3b627abcf4d03423d7a7a7cf6103423d3a7a3cf4703423d5aa43c66712d551d601c9474a90b00ac0a5548380521172a40c125029551fe80782c2a8fb078c1e8813ca8f717040ca54798c86510aa3bd00f237951d61478070a8e71a3c3458b90a8e3033c0718534a8df04b40b7546d89fa2b0aa35c19328cb006ca32546986ae0efaa33c08b01123bdaa32c02d08b9518e017802d06de43b27e7c38f1f9d5186085808496bb27a44f285e313e517fe2ff8b5ca8bf085c1898274a4d704849358166a8bb0c341a453ff82524ffaa2dc107040501fe0b6816b019e01faa2cc00d0026096aa2bc1f11321515653881f1133d514e27d84ef0c09514627d86aea89f1b442529060a89b04840b5544b863609eaa24c1e502d94f5e9eb85cea88f176430346c186361b02a22c4e90a3d510e02d8258a883144c21f86d1216e4af275ecebd071648f2233c4670c9d4d2643d9348895f139429c84af09c550fe44388d2a87b12dc2e7523da6d648f47cb543b9122220aa1cc05b1e41322e3858c8aa867076c0c952e181fa4b823aec419008e1d72954c05f25514ce68eb8278a533024c18980e6858f13c420d846e843f0b1c161821f0cf1357e0ea93388d8b19d436249578c4219ea4a8c6b10cf5253e28b868b1abd2486420881c802f005ca19928f11fe197432d890f2532242c48388f50e8e1a2c38c861912421a5c3688bad0c9d241607a8074802f50cc00b894300d601a41d6943912a1005e0349433120a01ac00b85e3129e0eb44ab9439874e0d948c748978d1a225aa19c017120a50e438e87210e3e50cc1d68942a87324142f1871d0e42253c1d68956a86f13e410487fea86b0d441df4fcf871a429a7d8c06d00d601a47e78fb10c963f1aa19c9510bc6255aa18c1390ad950be2a985aaa00b01ac03487050dfa0e9a09dc039200a04eaa16c58b00214e7e30c868b119e23444698877110a1d949cf542b862e403c9264ebd8e263af2232c1cf08c94bee1c792faa0c31a148304d978d0a365a9dac6752769439e34290e699b31cb466c4cef8e5a33ba908c12126b13f76030921083db0c440f648b781e63f7240bc38b26011ffe32587ff24610ce6248803b00e5004640b848b234e22dc0088003067138b60448e2c96131c2c58454298e6622927a5c70b1e95509e02c91b10299509638e873b8e761d1aa11c05908b55086087925a8f230cbc20946b78d6e1e42a0fc4ad0b9d22662ee8898a83b015402c81c0a837023c04a84e2a833024404a85d4a82f382498584dca82b058c2d2541382c60e9aa07d36726f53e8e7d190ef082240f2a05c7050dfa0e92a04c3eb13e9501e20283a4a6ef03449bb53d180b20542865c1df03812fae3938beaa0df142430942dd855a0b72677c7330e5e33ba66cc7310e663362834c44f0a9e15ea376c6ed0fd1419e0ef937d04053c5678a906f05a2419a792c6950a223cea790c09527a13c5e78b90cb1e4a0b548394f179e2e0b3c16d8f209e2f3c5c168906896e30fb41f58b70a80b0fac1df53fd851e4aba0c3c18703664ff28b9c18922e543f62a990fca7eb03949fa540386160c4433d540186160b0a9ffc1e102d14ff608980e6a50b038494253f581a60d029efc1e10252059a9eec1e3033514ce0158532a7a3108c01853cf81ca0b0a064c4f301914f2e18a82ca8567199c159442f885e12e29e4c3a7074607940b44555a75e4dec2aa53c7863209da9ddc31d0d914ec62c58e2ca75f0d7487e53ab8772269a927d24f074143fe74f90f9090e43fa9d2c55b0b9e174425d818923494e8e0c385d0967b0fac6234b3996720f9459e4b3187da2cc29ced0ef20fa0b3c868538f874e4e1e0968708a6fb03440678404914b1c34452537b8e4e4e1a9bcc67f0d6a0b0a9bac36106c600c29b3c36726cd463e03580dd231d4b065e286e0979f0154960459b8b3616543844bc581a2034c3644bb9979e2f142ec8bb8a6cf0da40184e4b9d36162c7255363863609da91ac06324694d56393855706d21c228e8c5470bd6474298ec70707450f0e38783c298970fac1f68c4aa633279c2f589e49f47102c2069030943b0f9450e4db19b62297c2f58a5297a73e8c5e952ff94ce4b962ec8a5ca4d349a42058411207d49a6878840d206505960b28c4ca47f36b44d151e98e42) (q (ReplayFast.packedGroup 6 0x2044a9d80e3288a53a2a9dcedd06361b0c3308f311db61f4c3a98ee5058e53fc768953987321922a99c0390a12141c8c195331dc2198424894fb0ece494c4058f311db61d4c7728f9d09d2106425355378d9a54d614d8edcaa670c6c28386c2aa63007413b552f809a53a2a8cc2a508d9465e14c94ec850301341408ed4907b0e341048283060a09943e6924b234e20540048158894b0e34768437f853220f2026c4a51dc601341bf4f2f86224a1a252c107094a3b6414e9519003e4802252c4a506ff3b7c79792f0809b013477691971db24bc415182a51dae3b741bf850101fe3b9aa7ed31b1dad465e083919725bf0a749005197853a00749e344a5894a0dfa797c2a5107b102c76e437f820e019c0ef837f1dc60134776831d25bd0dfe033810721c63b6c90d8ed725e20a9476e82ff041209fc12e81df06fe09943e492371e6254bc77686670bbf382477244a5894a3b6414e8f2e894b140c27f84e700ce041c0ef952f1dda1294a7e8edc894b0c1c083921b1dae082412e80631dca02347758ee7050e03f436691651dc23dd41bf82650f921f449258827107a205425285df232d54be18e87770a0e00a4073437f870a041c76c838f06fe3b428cec40f1da9057e004800b02bd09b6136879b233954b627d8eeaaa57464c7145529838e0724a93ced12a4b0e6476f538782564e1aa90c20b05fe0a1413352098222548c77351f3a3e601d20aec1111dce548c07481091c52043476a95211db2071c01c808b01a60344a938ee32a4a09dc13e827f070a01c4904876706021e5476f815d072a0e6c2bf8c2aaa4f043476a81091c52044477380e929fe0042a92c02f01a611eaa91c4ed1dd554860e382ff25ed547e0b38ed0aa1315fc2c59508855707540e881cb1da23b4c1558ed4aa3b1e543e9838507320574768518989da4622a8dc66105955466797847aaa2f1b6c363551580ce04240735513881a3b7aa88c08b06022052966c2f905fe3b749668edaaa1f103476a4f35a1da3cd2a57c06b28ea01c476b8033041e00ec01890ed1dc10a0696894ec830753bc76a8483030503fe140820905f203f42828eeb1dca53a404684eb00ca53bc07f8819245a47ac40a826503aa07441c28ed105563b4aa22d4ef00ca3b7407e828f007201d43b388112406511476c82f9041253c41328eed070a14147758ee51fc20b1c0ea81d10afe3b447948ed2a88b53bc76e80fd051e00e403a876f0fce1d9c40884e72a1a3bb42828eeb1dca0234163857f0b163b44a5793ff07323b4c76f81cf2889543676e828f01fa0bf42f386cd20420cdc1678edaaa17041c7b18e2929de0a3c01c94faaa1305bc7685507a9da3b52a82c4f71dd5540e0ea8eea809b53f40268edcaa030ed420454fd854a4bc21a5c1df1fc5013608392d31dc2105c026917d24020d2c773404d820e4b4c77094fd009a3b5ca738ed9053a0212a73c28129ce192c40c91eb247553f6083857f29fe3b44a7e92d3082e3b82a7ec10703ba05a400d917d24023b9c1a582a51db903fe20d84f1058e11c407f8eed0c963b6414e92f081ff15fca7e94ff1da2077407f54ff8b163baa07fc10702d24ffc0b6910700363b4c1c28311063a0c5c18d917d24023b7476f8edb1db23b9c13f80fd041a03faa7ec57f01c63bac2c58ed102d2006c8ca54fb81ee01d2a7cc2fb1dbd49d61079274a9df122c2418e2922ca3b821a5d4ef069638a2a67c419299e3b828adc08b22b553de14082891dae38a4a7ad4f323ce3b9aa79d4f11c52486c08394e8a9e303f4183828928db122c9a952fb89aa51b2970d2fb1da1209618e864988163b7a2f3cedd06970bf407e827f09164d4c76c86cd09d6377c14b8ed7007201d43b3876f0ee220943f3883d066e4b8429182cd0d2a0b3c2058edb1dbe085c1a591bb1da6198404486ab0d5a4aa432485e7246553be13f829d05463b6476b943709063b848b294e883073b840c194ed88223b72a75d2e905063b5aa74c4111da9539e325841709f211d2a72c3c507be46f2765c17301cd3ae67658eb90916450a765c483090e3b2a66ac72f19a9538e4e894e18d2a28e2a6fc691138d53761f58cc699d733ac1f28ca4a9b7327c1f28ce6989f0fb41f58c4e98a30fb41f58c5096fb165c2c9870896e32dc45be83e5170d287650e9409a81228229c5d38b149d53662cf8708a9af27244c18139137d3356398873319a953567ba8f929f3b53547ce84c91dcd535626584c51dc9511617d92a8a45303dc914944490731314a2286671072209c25354d3870a2302a22c4c5288953461d281e30265533e0279200a99b13ec90454cb885e12e4a5f8708a7174e2c4f954c98e120f3433f54c7936607c44c054c5825e064a59ec3ed167931f663e83e51999334666883e519112dce1ed8b72a8331a445c451d5875a27da7f3c45f084613827b4c01d005e117a7aac1f123a9080606a80cb04013d3e28a860a9def5304381941892bb0ab404a808f0126024404c8f1d1dee12840ba895c9e8b1144a0d495b8e621ccc4ad43a99e7a009400c83a89e130b541688f6892971c2c4a54f059e12068c7f6492392463d12781cf031fce068c7aa4e6f83463c1272cce591e9d38be73794c51c5e0b3c71954c585a20b5473854c381ae03541ff45e9819617a21fbc09301220fd41fb54c1812a024c33f4e8f8aea) (ReplayFast.packedGroup 6 0x15fc2fe86011dd23b542cc804d1dc638a424582c68eb714143388ff484371d6c775821904362df47748217005e007423d8eed1db60c0c045815b01a6140c77286810cce17bc96f8e288bdf17f4277805f092a1f2c0be92b51a86348c29185ef0ec11d6e017847c84db0c1c2c5864b04d90c061808eda856710340868ed484d313bc184881484bf022c0ad828b071649fc9258fdf1dd508d6185823483c30a2448241818222497a08dc31124b5045e181811703ae072c76f8ed5061e122c0ad811b04fe4d4c14d8ed8823700447f141178916056c27c80650606022c4398767022e192c76c90171dae00e4a9d8074822f022c18184f900ca056c3c391eb0f12206c24580110eb6046c2398ed10afe54ec76c94d302d902d618182b280671ddc7764011918600cc08b8ee700223b8c071849123063b82019c1171dce548c08b8ee702b6097c8ef8ed5006638a40c08edf03ca3b440f18ed3016a3b641c7934f0f3a10448f58edd25d23b5c104828304d106068ef950e8067045c773815b016a3b6401980890002002476981e103c63b4476f9321030100ce8ef8ed5022e3b9c0ad80111dc602d476c80e300663bb48c18ee1119a0bfc17c8edb1dba525477583391f3a180495148cd822e3b9c0ad825f016a3b640e192c48067045c773815b04be004477180b51db2018c0e180e3060e20549619247050a0ce40398ed71dc200cc00184210c861204959857f119a3cdc9d5c5991da1477e08b8ee702b602d476c81c3009a07740ef8e291da24e4476f415b81ee03ec0ad4e2d809a3b5212fc25f118738a40088ee301c6033c41e847a84bf004477180b51db2070c071825f08f638242108ee51dc2023401d828b2551097e05a8ed9060a098c12f8edf23be4eaa008c0b51db2004476881e51dbe0c1408b8ee703ba3b5407d88c31c52122c27591890c9638b477651898516107a716c1171dce004476881dd1daa03ec0f08ed30112070c05a8ed900c6079476f83051dd6230c714848b23121b2c07180e10d521b1a461c0b51db2018c08b8ee700223b440ee8ed501f613ac0f08ed30112070c0f28edf060a2054925922d019e230c8c98385009e01fc770857f056f120c15b4011a9fe0042461c0b51db2033c90d80851dae09fc9804011822e3b9c4618ed509d603ec00882811c51230e08b8ee709d602d476c804d03b6077c7148ed31dd63b7c07b858b118520f600f91928ee754bc71441179c5a38a40268ed5016a3b643b98edd05f203e408b477381c2546208bc0b51db23bac95081170112002476981e103c63b4476f877307261e6c41e52a189ee5334771483d816a3b647168e2923ce53f208bce2d1c52479c76b80b51db2018c0e187850f0e469c8f5883d022e3b4241ec0b51db2079476f838b2635045e7168e2923ce3b5c05a8ed900c6070c3b9811703c620f476f4773816a3b640e187729c5b02d476c8e2d1dbe07940f18ed11da64a848d3934ea54338b476f8eeb03c6077c76a80f325423b8ca668ed3011202d476c806303861db494e8ed727621e12a66c4fb09e610a677684291dc94ec605a8ed901c20bfc17c94cca54338b476f81e31da602240ef8ed501e63bac0f28ed1022e02d476c81c301c213dc2c592a1246a4ec48d38edd05fe1db476d929d046a3b5a716ce2d1da20774a87442988521dda716c0b51db20e4c18281c32a2638b476a80f325ed544e05a8ed90f3a47ac14580b51db20e4c0e180e11dfa4c0493f80f51dae533676d8edd046b0b8c11a51dfa3ea01e23c1d00f059502d68ef8795016a3b7c3c1950ea2df038c06785388f0707742528e2c852b03e407a815b9daa013471440b5a3be1e543c18295038607940f18ed1022e02d40ad8eed2a8245ba8efc2950ece477c1f9c3f31c51477e14a829b052e3b7476b80f528e91e0e14a8297052a3b5c3c195349c5b07740ed91de8f0738b47148039070a1e0c07a80710ece1e5432493ab83ca078c8efd1df1da1465e23f8ee29c5b0a541f9c04d232e3b5214ac29503ba3b540f29512852b38b414a83f31da10a5607082771daa077c76f81db1da61e0c10c8217052a3b6a1f9ce290f0603cc1f98eed06fe083c76b803900e21d9c3ca95130386078caa0811702b50fce71480f3038654b4aa293ab0002000c01c8fdd1dae0bf418195131dba0fcc76d53ab8f06551407981c3275601c40049018a757017c3c181c301e6551470791e51da60c240f18ede8f071e0c13f8e2d819e02123c1c0e11c52401ca99437f81c209da14ac3d32755046e2c58472816b09fc05a81df0f063b5205acedf06fe3b7c13f8e290236000400480b500e207d63b3879503e9046e7148edf0612544c76a81db1da63bac27d8e2d00723b5c14a811b01ea3b72716ceeb09f60c2413f80610386479407a95348f07078c7698089232e38a4aa38783299a38b23c1ceeb09f6078c7698089022e070c07180e11c5203ccaa393b10f063b8aaa3c2fd2a6955161c280e104f5477e9028ed2881f103c76f434585c60d12716c20f1dad046e08d808903860e347ee43f3a3be0fcc7d34783811238b43c1857f007648e477054cd83be3b54a668eeaaa87480471455418afe00bca9f94ff1dc554fe2838480aa7b3b541cc9512aa77405ca99c2911dad494e13f831b053a0a6c14b8e291dba3b5c01c95331dc6122ca7d876724a6)))) (q (q (ReplayFast.packedGroup 6 0x6043848eeb03a21e143c4920710c620b407c8ee505eb19c41f941cf8d8e1b6c1438edc83031d141ce840681f307446ef8de1083617148d584ab07761984334866527761ce496e85f88177010c76f82991db2018c0948ed3011202e408a801b004a377c6f080d309ce03e405d8edb0302179c77182f51dda1e642828ee71dd63b940e885c50306106c3c288150f12481c916882d2356073c16384ab0776191c32684648bcf060413f82991db203e405d8edb09ce034c03181291da6022405c85030a0e3bac7728eed03a217143c4882d1192533c1e2c28b1c51060614c8ed901f202ec76d84e700863b7c0948ed30022060477185030a0e3bac7728eed03a2199c3d04181878a3b9c14c8ed901f202ec76d820d09ce018c0948ed3011202e408a8ddf1bc2060477685051dd63b940e885c50306106c3c288150f12096c903922d105a191c32691ab058e12ac1dd84658b0e19948b8418189ce04a476980b903010f1607c80bb1db6139c06980431dbe0a6476c81291da602e401284ff0f323b8c77681819dd6192c0e8915a81f30a6476c81291da604b4008815b03fa3b9c77684ff09fa3b8c77585d71dca192c2e280f91c5203cc76a92431dd2123469040f982b63b9c0268ed501f2060476e42f5a9ee3b7414594eb1c5102ee0948ed3017603060e88eea8177139c06980431dbe0a6476c806302523b4c04480b900361e143c388150f12481c8f58865245a20b405d8eed0182140c27e8ee31dce192c0e78013246209fca7b8edd05ea198490e86aa85eb00ac0f7c3c50595073e06988b12a5503060948ed3011202e427382991db2018c3c292070f1220b405d811500563b9406082cb076a46ac77540c19dca139c04480b900c61e244168661112603042e28eea8183139c016801b095612a420c84c308ba3b8205dc4e7022a00ac28385051dc63bac77285c52356106c060404385323b6403181291da6022405c81150056073c05d81fd05ea481c02184e70a0e14143c48ee31dd63b9441685c52356106c1dc81ef0955010e05d81fd02523b4c04480b9039e0a6476c8063005a04ac096839f0f1220b417a9207022a00ac77580431dca17148d583b91db6493433986610e1212ac20d8ee30b3e54fa021ced300860fce2e884c08087018c330867500863b6a1cfceeb09ee13cc7718ee5067f54fc3ad94d885eb02ec0fe81291da6073c14c8ed900c6022405c802d0f0a3bac27b87771dc507f60108025002203a40ad80e70a023b9a05dc1291da6073c14c8ed90172045401080250056004477682f501d2056c0738ee709fe13f47718eeb1dca192c39e85c5017622544159451118e07be330924d1db502ee0ad8ee71dd613f477285c50176481c431817f0bea06742fd81ef03fa3b5217aceed02523b4c0e782991db2018c04480b92a5a1e1c3c2881523d6218c91682f50afe0cfc771864b08ea004c963433f8afe04a476981cf005a16647758ee90e7a3f4c9858ee685eb04a476980890172073c14c8ed900c654b43c3886523d600b477582f50c9611f477142f58e7a0a6476c80b900565144330924d1db645d41c281291da60a6476c812b017200ac9268edb0716073c1f1806301120aa41dc917507a6314c3e6924b10022054353846485330bd477192ff07323b7c0b1839f02523b4c0968021004a004414c80e902b6039c77384fd0a023b942eb8eed1dd61d3c2e2873d2596362a14cc02b04ee09fc17a8ee302523b4c97f83991dbe073c04480b9067e3b9c275840b081a3b7476a9017053253bc76b8e2900724aa219fc1291da64bfc1cc8edf05ea3b8c0158277067e3bb4010802500225084a87433f80ca073c04480b90042009400884f90f0a1e249038863105a0cfc77383f301ce3d8c088950687e73b9c27c81cf022a377c6f084fd1dca3bac20d85c50e7a05fc46284ab0bea16043319364867f0a74714829b0bcd0bd60948ed325fe0e6476f812d073e058c016802b04ee54fc23c84811dda3b9427f8ee71dd6175c3a795370b8a1cf432e8db2818312ac05fc3b52a3502e617a802b017e09f41b48385067e3bb406080bf01720bd4015827704fe0a6c76e82f705f63b6c76f867307320e6c3848ed102623b4c1f98e0f0072401c76b433f817e0bd401582fd06133b74180c29b04ed0b161e88ed2818302fc1628eed06063b6c9af830901810b1605f82f5022a00ac16285010a0e14147738ee31dd63b9413e838503060c04768858b1abe46a41634301805602fc17a827d025a0e7c1cc8edf28560c020c1c48b030638a2162c0bf05ea0084012802b0022039c16282cb1db60bdc76e86c3067e09da162c02505ea008400880e7017e00ac13e86c304ee1b2419f83f529f23b72063c3d723760f4a05fced9060a0bfc76f8edb078a3b6417c8edd0022009417a80bf2a2a38a41828edf00423ee476a88c31dce0bfc76d83071dda031c05c802d00560b2c33983ff0faa0da49bd879d1dd604b4a9f8ed1285a3b8a05fced9060a3b7c17a8011017e101417f8edb060a03061e28ede817f0c1c77685051dca141c771841b1dd600844618ee705fe3b6c17c8edd060a3b7c06380c3018202fc17a811500561ce435d82c505960b8c1da83d11dae3b4c10485c523561e8c3d4875910ce00e42fa8e290c0238b2461c3071dda004428092cc8f3b1d1433987088ec3) (q (ReplayFast.packedGroup 6 0x3cc97b92cd05fe4a5476d411b8a021b648c8918681f30084008902e818311b477340bfa9ca3f22030c1cb1fc1010e088811a804303e477195051dd6018402183850056008476c80b9863209f2021c0211db2018418c80431da2075407c8ee30b1606047698131025e02e408a802b017e4914045808d1db63b941e8935f04fa19dc1cd8708817f00ac14a830880c3008476c802b06023b7c07c8ee3022a010c76880bf1abe485c0108ed903aa162c0c08ed3025e018405c802b248a544476d8313072209f477683a5140a1c9439e89788043096c19f8edd01f23b8c0fe8eed0c9603040218ed103aa162c05c81150042057c92240c181f23b8c0218ed1022a0c2c1878edb1dbe0e4c0608d5e83fb0cfc76e831103fa0e460c08ed3005a00ac045808d1db60e4477241fd867e3b7418881fd00863b440ea80f91dc6162c05c81151e6d0cfe0218ed103aa03e4771858b0172045414a833f1c52013476a84091dda3cdc015808b011a3b6c772839d0cea522a204c29500863b440ea80f91dc6162c05c83b98c9653dc0f7439d83023b4c1e8840e867f0a5419f43918a0a19d4165819109810cfe0218ed1017209b60ea92f683df170ca2c8474830307bc0c08eed07723b640218ed1039a02e40128011062207f4136951525ee38a2136c1811dda010c76881cd011203e477180610172139c28285010f123b947758ee71036106c2c5818308dd07be0218ed107723b641c780f91dc6541476e8295067d06061dc8ed900863b440e6808901f23b8c05c864b09f20e441368edd052a06041ce8e29072607bc76f426d872203e477183b91db2010c768830b061e3b6c76f820d072609b4775439181f23b8c1dc8ed90c96010c7688391071e00821c8c0431da20ee476c838f0739008607c8ee300863b4408a8021004a0044074815b01ce3b9c27e8eeb07223b921dcc02b07720c0614a8edd061a0c021dcc40900863b441dc83191dbe0e3419f43b98112010c76881cd017201842048785234e03e4771811500560ee413e440981f2541477143b9870a0e7e6af8eea873b03e477184f9067f03e477180431da202240e68115017253fc922429989fe3b9a12dc043071e3b420f7c30f062a3b7476d82950512456a0e7c28b1db103e6016847b01f20e140218ed10056039413e812b871e3b6207cd3031dd6010c76884e703aa13fc773815b022a02e42818ee5011a3f7203ac0f900e904a614481e101f3001413240c18f3645d205fc0430949018e2818eeb0b8a3b92021c0b9022a00b4094812b025a3b4c0448043017e03047768311063a0c5c18d8edd1dbe3b6c76c82950772018c07c8ee31dd60cfc77291ab09e647f207cc04301823bb41888edd06363b64143831d1dbe0c5c76d879f00860304776831b1db2018c0948ed3063a3b7c18b8edb077208341888edd052a02fc07280890172045401687c9249648dc8ff8815057206142788661039d03060f787c9008603e476e830d1db20c3c76f830b1db60304771838b118107be0948ed3008603e476e830f1dbe0c2c76d83b9061a3b6410680bf01ca02e408a802d246e47fc15c81850cc2199c0e7c5c109823b9207cc04301f23b6418c864881f3010c068801b01f209fc144954281f30a5477584fb01f1060614a864b202a53d476b40f9817e018c0948ed3011202e440a922d0f0e47ac00880c11dc6192c918921300260e1423a857f02d9030602180e5260502fe09480bb81823b4a021c0bb00864c0c7714043817e3b940c08eed01f2009401080110176039c07480431dbe0a6476c806302523b4c044812d01720454016864b09f20e7476a81c50f0a1e1c90985c304b6481c4328eeb07e60e14009866108ea1abc2f587392a02061205fc1811dda03e40128021002202ec07380e905323b6403181291da6022405c8115005613d40e7873903de3b8c325839d1daa07143c2878722b6481c4328eeb1db646ac05f86ae873b03a40268f6329de4d4c71441ef817600b424081cf0e72060477684f5004a008400880bb01ce03a414c8ed900c604a47698089017215fc77581d10b8a1e1443185f8839f060477684f5004a008400880bb01ce03a40218edf05323b6403181291da6022405c8115039e058c2048eeb076a07448fe91aa839f073c77180bb005a12020e7c1811dda0a6476c864b0739060607c80250042004405d80e701d2010c76f82991db2018c0948ed3011204b409580b9005a07bc23286610bce3b940c0839f0e1219cc2038edb070a058c106927f0f92492c91b8827102a0ae40bc81ce8303004402181811dbd179e33881810e1111960f780bb00864eec76f439d81f2009401080110176039c07480431dbe0a6476c81291da602e408a84f11dd6018c04481d124261e141c2920708120ed48d541ef81f2009401080110176039c07480431dbe0a6476c806302523b4c044812d025602e408a802d00561ce43a287091dd6074417a8ee509e617143c287870f12481c43191eb105a46ac2fc83b50afe073c1658edb262a49fa0e7c661095654fc20d8ee281f302ec01680f908f63b8a07cc025002202ec14c8ed901f23bb4a7b8edd2a2a0f1207cc2991db202ec0218edf01f23b6c0e7812b025a00ac3ce81ee81f300b4094812b025a02ec01280210022039c14c8ed9073e03a40218edf00c63b4c04480b9022a) (ReplayFast.packedGroup 6 0x47c76b819b1db6431c3e49237016a056c772809501ce0c441878eed1dbe13bc12f415b823e3b5c0cd8edb1dba030486387c9246e02d40ad80f91dce03cc03682811c520044274825f1dbe0c3c49380e6816b08340ad8edd01e6039428185071dca3bb494980b48337056c07c8ee71dba03cc03682811c52004496481ed25fa140c3658ee11dca00ec2489228823f03e47738edd01e601b406082811c52004408f415b81f23b9c76e80f300da03041408e29002209fc150829b1dae3b6408fc11f0ece480ca90923b1db63bb428392c8823f0a04714815b253903e676e80f300da03041408e290022377c6f0850902361b7c27f8fab1dda4b2429c8edb060603e476c820d023e09fc15082671dae1f243e89203007248dc401876725de3b543068eeb1dd24a8403b84931dc213547728667016a1aac16b8e02823f004407984ff01f23b6403692c91db6083436f811b1dda03041a182cd023e1f2491b80b50bbd047e14082331c5103e614d830d220903ce08f86df01e63b6414d945c81e7047c36f80f91dc60a0471480f31dca060477084871dc603e408f86df01e63b940c08ee1082e046c77681170469060626a853481e73b8c08f811b1dda13e436f80f901820a04714841b030203cc76a819b08e2204c11a923704fe0d241a1830b059a3b6c10680b4846b13e43ff9437041a3b5c11a8eda83370a04714848d0a7218347744181811a047c08d8eed060e3b8c27c86df01f203041408e290042004408b841f091a14e4774860d1dd63b540e5921303de0e14a84411f81f23b8c06082811c520044773815b091613ac0cd8ee5255a48b441d81811db6024c95f8ed904da1b2c36d851f1dda3dd4183811f25fa0a1476b41818552066c7728ee3050238a4773848b01f200441638ed905364b6c0c092bf0d02521c77642c781820a0471492ad103247ac119c28b218d066e7718ee709d60a04714848b02b603e40608011012a4afc76c819b04da08cc76d426d81820a04714801106164b241a3834900d20b8c13f8ed11dae0e3c167423385fe46220f6c30b0689066e07c8011012a4afc76c8ee71dc60a0471486db1dda0c1c145811f850238a40ad946c822f0a041e240f981823b8c07c93f5018203e407282811c523cbc2368eed1dce0b9408b8eda81f30a04714827f05420a6c76b8ed90072047c776923b0fa2480c40d876702763b9c27e8eeb1dca22fc80080f91da104ee24594fa823f0a0471480390042004408d8ee71dd6056c20e848b2a120e1416740c1850238a401080111bbe37840608ed9066e09fc1508ed70072066c771864b0c9a191c776811b0db607b477382cd02b6122c275823329f63bac3b387691022480c40587c1102e3f5c76f837304da1414772808d08360b1c09d85870b1654243c586fb070a223c08f927f067d09b63258eed06220044361866108d60b9476d419b83363b9c7d591851c12138a0cdc2811c520cdc1508ed7007209fc0608ed902b60d0427385030a0e3bac7728eed060e0e44770842108fa05f40cd84951dd216641368ed0833702340ad82811c52008400894fb25521d9c0ea81d103ae20447688ed31dbe167c2ce87610b32066c1e7857924561c24261863d08b10e4628484911f3a48a420c94fb0d321d9c40584a686830a04714833705423b5c01c80c11db209fc00891831dc21244a7d87672406205c76f830f05310cfe6cb85c5095504260848ed0866f030476c8f2f1dda192c7718e09066e3b9c7d5918509c50cde19b830b05ca0d020dcc4950bfa06e4a7d433782b63cbc77680c11db2192c7718e091dca13d40468307050238a476d820d0cce0cdc7708421230611f49fa8eeb059a19f405a85ef251a3ba48cd93aa866f199c28484f5007612447ce8419242a20e43168dfa84670a14104803929f608cc189c7c50edd0a6603680e7005211ea060c29b061a030414d90211db600441898eed061a441414c8ee3050238a408bc1171dd50c4e14d830d250d0a6618682811c5207f414c42cfa3e200e48f942b1a3ae09da0c1c2cf066d04262cc816881ff04240424075804200440b4404d9dc63b640268ed701fe3bb4a788772809b0be4032815b09ce034c010801129e63bb42828ee51dd6023420d8183009a1e1c439881523d61d9c916846f2a120e1403a921b1c51013601080110396075476a8ed1009a03e471482c71032206c8f5877105a601d207fc2f9064214147728eeb030602340ad84e701ca004407f8e290072511495482ab83963b52103ceed0a0a3b94775818308360234103806502b6139c01080111bbe378412e820f042e3b5c76d82f7059e0aac3c3881505624a349168f3108de11c433495090b12161c2c585211da20edca9242ab85560c260ea81d72a4d07f60fe85070536086c13b41fd82ba00440fe415d82ba0a6c996415da02e3b5c01c810d1daa0444773805f01d254a414880710536491c81095231db654440ae952686030a2414a924700f10b4e1c281668067108414a85230d9a00ca12dc6210c89060618d91048237046c28481811ec6541a0c0cedd0db214040c0882523221b1a0c0c6d90a0214e476e860d29d1057e9708e28823700442808111062207f476c82d30db2046c29a85390c1a3bac76a81cb030238a40af8ed100d2010c2de893883fb0a6c8824181aa2a0a94911415f8022))) (q (ReplayFast.packedGroup 6 0x240038ed103a6003c0198f63233900ce1c280071da238f41408e290ece0a4c0844013800e3b440e982811c520e14026921f1db9003600688731fba1d9c001833900e63b842458011a3063b8a006c00f02223b9c0038ed101d20a04714808b00123b6c0ac92fd234e3b843b683388017001c12e83a0800f003c00380d301a200440198ed9001a09fc03e800b060e0c147768edf07ea545a005c0331db2004c9018011070a003413f927f1db6003c003807d00ea1c9c05a810d1daa03a41408e2900be0994005887326760714162400d80663b641408e290516003205ac00f2412001a006c0331db200441c2801324061ff40078007021a3b540888ee701d20a04714805f001a238c93f92471db601f41da80b51dbe0724182826907e221cc7768739178a13a433a8ee4816b01d40078007021a3b541e881c1211e531a03ec0331db2004c9018011070a49fc76d885d001e001c0868ed502223b9c03a857f01d20a047148fa71dae14dc980920901863b7c9be87391dd618042fb40338022003c003810d2a790046008802102cd004e0078007050238a4009815d1db1004e3b382811c520a2c006c00f000e0444773807501d20a0471493411dd21664771848b00f1001e03a80071dc6166477482811c52004c24a800d1dcd004e03a80071dc63bac2cc8ee9050238a476e80b51db2003c07483011076003477384ed0bfa147429180331eea1b34214400d9dba003c08794e8800f003400387672406204476e80b51db20be41408e29051201d42bf802100223bac27b846f00260b4c132400d800e1d9c76e80b51db20be403a857f050238a42458ee7023e00347754007804200440b38edd016a3b6403a857f070a3bac17c82811c520a2400784f70182072c76a8f6329de04ec094800700fa1f42060c00f01d20a04714805f03de047c773848b267a000409d40b59dba0044010953902cd018e14b8274801b13dc408800f01d20a04714805f08e611d4245800d1ec60aac439404d8566003e0108011001e3bac0ea8ed102d2003c0ad80c51dce02ec0268ee301823b6405a8295050238a42cc8ee91dd612542fe8e0906023b9441d851d00663dd2007c0c51dce02ec0268ee300da02d40608ed905f20a047148289052a004408d8edb001e3b8401d849102124aa43b3808d0016480c77282650a063ce41c58ede801f02ec0268ee3016a030476c82f9050238a414a805f0842003c40a804d1dc6023477285032305003e0268ee308f6492c0268ee308fa0a04714805f016a0a5405d80c11db20be40268ee30a063b94046878123fe0a24072811b1db600440798edf02561ce420387d5070a0ed41e882651da6003c0318184825715fc05a80c11db20be414a82811c52017c05d804d1dc6140c772808d0f12200c4338289018a3b9c2838eed0d9a1f8c1668eeb01ca046c76d8fd30d5a3ba433085930b2e528a08dc0c51dce02ec0268ee3016a030476c82f9050238a4144829500be0044045820d201220549468865248e042477084211c121ddc23d8ee51dda039433386cd05721ab41f587a11dbd042601d849129f5031608d804d1dc60a0471480b501823b641448295230a3b8401d80c5254e20a2062c04d1dc613fc23d8415018a3b94776801100da04ac0848f391db6008446485c11dd6072c0e88ed51da606cc0ca412b816a030476c82f9052a0314772808d050238a402f80bb009a3b8c14491851dc200ec8f241099dbe075c77540c5809a382477140bba5423baa026c0210022013406280ba809b0084008804d070a547c02680c1025501360608ed9009a3b9c08f82811c5202d414482f904d6480c3b387d11036042414a8021002201c400384750afe05a40add5031da104260108011017702ec8178108823f192c07c4109aa0a013477380b501823b6417c8295077203e608d8eec817702d40608ed90502057a026c463016a030476c82f9050238a41448295002253c4026848b09d63bb405d8edb01260c5c07380691da203e446c810881f3074c0ad8ede8177030476c82811c5202d414494f11dda118c02680f91dbe0c7408f815b1da2142c04880ba82b70c7400881cd038e3b4c76a8091252e039a08fc0c11db2022c27582811c52122c05a82f905120a54084c05f10e61d9c03c40f981823b64106808b09d60a04714848b016a0be4144829500be008400880f9102a4cf4925857f04ca0e4c0b48ed081f313ac1408e29091602d40608ed905f20a24010801103a63b4407c82650fa2480c3b381e1000e05a42bf807c81f303041c58ed88183030418c8edf01e7102c05a40c180d600440608ee724323b9477580c11dce02d4010801102363bb407982fd052a0a04714805f0ac61d9c80394751dad03ce18481d52a3d03060608ee3016a0c841408e290022401c76b8039051e04ec3b787e72a1a03cc13b8207220903ce0608ee3016a0c848038ed7050238a4147803902761dbc3f3950d1dda0a5492986cb01f203cc76d40f985ee060a079c06b016a0c841408e2900224a64a7694451da9030605a8295050238a40108011200e3b5c7758039051e13b40608eed04360bf4366827d03720e141848ee91c123b94046921f021103060088507053102d61408e291dba03cc07c8ee7016a3b6418681fc816b0a04714828b01f23b9c76e80f300da03041408e290022) (q (ReplayFast.packedGroup 6 0x3062283c421085615ea281cd0f1a4e178c68e44fb88f24bcc27044f580ae4732279c0550846136422e418189fa0602277c6ff263d01f603e8eb9091a12242428eb680fb01f42778493091e3afa277d139092a3aca03ec07d2275139e37e87050305132618c827a898f1ccc8c644ab864e1a8c36944a99bca4582252d3fd0dad11d63858e0288e71754238c1b709c111b6305886f0eca45a2232ce7904c1118e28b8ba120f510a6349919f2661107e2ee8e14883b4af421f8c3688331a7c18141598d1a056220ac25d0ca5103e34f939f2741102638688b487e316f42bc439f88820e7c9b843c5a8de44242bc43bd8816228a1dcc50100190ede38586190d22467c95e439fa76e18ca1cec54f018a3dc21cdc6190c9d01f603e914c872b15341a9933e87273fc429a860e834f04e40d34391845a3b221a2c61d0d4a19421a0c7250746529c1d3433f8e161c346824339896a173c2ad814d00b2014486743378c324e84184d43f25210c1633f8679062e1b1a181ce130da10c0634f807885ff2f4c5ed8a44840f15d410342fd80b23a3a17dc10d04050b96a5f809a85c71a7c9b5943f0ca10b5e160822085a716f472942cf86a20de2163c65d07622c82162c3a5074e0c6415842bd81720a9a15cc6ff0ae21caa159c49f0f790aae3de94250bb50a661ae8554852b1c343998bbf23190a262a987de85031cb481342758b5e3a72136c0330e0622ea135c5af27d109a61f5874284cf03c433f426589d2131c254425f8c321c6437d42358b66176493642338d0a44a2117c72f26c1089638c884b11023ffa10dc8cf0fe621542e483be841b173c0cc41ef9d6e131c75a41e183c207bc5a9420780b24efc22f4041875e27da01fc035007e010473a41fd803a00ac0a641f581a23e0a0e3c1c7249107ce5ff8bf508862fda0f7cb5103c210f45a441ed80b214320f0cb3f16a1075e4cc8a49027227b20e9c7331121073e3f2874a839b079418c83fe839313f425c41c5855a01ca0dcc1272781066e33687f7077906562da870f0a2e110434590e1129e46845528f3b1c0621aca298225045e150c2a281f303d60c9c8fd4185a0a613247894183813611f20bfc02f05860b2418b92e682bf12d48af415d8c5200ca076c04101da06843bc817e82b700ac00d825482b31454368412b8d0a322a094c6b10e91047e35a86b28237114c2bd41178dd61b9c45a410987aa101207cc68d176d03ce1978791100e1b4a062c02d003e052a061c5d91b3d03066c385e31b4502fe6d28d891b6502f601684b881771bfc38383a4816b11a432a4089a7fe1c841d2407d9d72124476040798d16186436890b70c6501d62a5949c80e71a0c5af40718d321b42031c2ad2931013615e867e807700c431482c1006712d433f402189ba138c009c105015500463868bdc801f1c1437e83a2801b0c747db400ba8120fb450e400983c6432a003c3110dba0d1a002c6bf0d8e141433f400185020014000800f000e3b7408982fd01f1001e003804d1db1001e1408e29000a3b5400080c3001e033401082f911860c1417f8edd1dce3b7c76d80071da60f447e48fa7033a3b5c45b86011dd5001e0038ed1071e000417f8edb001e0be476e8009050238a40748e0f007600e477092fd1dad00261408e29039e0a040048e28800b000400782811c52043476e82f91db2002c14780051dad002e000800f021a3b7417d8edf05ee3b6c17c8ed90186001c768800b1dc600343b394ff2a3900360078f63050238a40868edd00163b8c24580e900f1002e00082fb1dbe0bdc76d82f91db2030c00780e901a6032c1408e2900421f4c1ca839b185615fca57951d0ecd000605d8000800b003c068820f04fe09da000c2811c52001476c8001001309fc14982911dba3b5c10792d88007034413d4001801600040028ed9001a001c768800f01d20a04714805f23ca000c01c8fdd1dae0e14004400d8042022c0448edb1da6085c05f4005822e00040038ed1001a540c002400b800e056a002c00b1dba045c0038ed1001e03a406982811c52017c439881523ca48d43b3924b000a15fc03c826708d2465a006c0071da2003c07482811c52022c04480bd1db63b4c95b91f68017001c768800f01d20a04714810d1daa071c97b4001800e3b4400780e901a60a04714805f1dbe074c0008edd02223b9c0058ed9072614dc0068ed6801700040268edc8003002c1408e2900020a3c14480331dae083c76c4001801e03a41408e29000e3b4476f81d300023bf476c400180160a04714800100723b5c004c20f001e03440314001800e3b4476f81d3050238a402f800f01d247940058edf000e3b44045800100123b6c0088ed7042200cc0fa80128067003c06882811c5209fc14482751db1004e00780e9050201c471440119dbe0a047148009000e3b440e9800f01d20e34039400b800e3b4476f81d3001e03a406682811c5200841c2800b1db2004c045808d00123b6c772821700663b84a1c8ed700223b9c08880731db90046010808b1db6085c0468ee5001e0334a1c8ed700120e140038ed101a60a04284804d1dba044c00887670f2a452c2bf9239073e3b8a008c00f01a6542c008407382b247d4a3a404d801e0a040ae8e288067004c0048001070a001c76881d3001e03a41408e2900663b740888ee70922406403940338026) (ReplayFast.packedGroup 6 0x40143ba918f074e0d3447a9191002e423c2de928f0cba196c48580db0e1e243c478890711fe23ec399868b0c3214fc38c80cc81b725344a189451276250429f87190e161a2c30c8733019b110426d406791da019c32e88e080cf037406d88c9080e23b446388c501be1b1c487865f07da0eb4035806900ce23544a480cd054e090449b832f1f7a0e3c84b40cd81ba033445f48d580d62352463c8c91225231647680dd01b6232420380df0cb6195c46386c7118a0fb403583af124a235634f90b11f61233621a861908d24c9c7549290919323b41d6871d01b6073c1ea88e8918f25541d78928918b0ebc495406d9f9e3f1a00bc06d00d216ac00b48c39d3242f475048c1850e39c245fc3db068d1d9e2358766916f3f3c7e3838b1f6901c63418070916338ec451c7030fbd226e41d8fca912b1c2c9d647dd82ea1f72433c6790cfe0c5ca3f45d5862a1752432d4490d510a1630c828490b31a3484e436d957e0db2230d0e708c241820d1c8591245067e0cf81a303423d920cfc001033e3c4a42ec68b078705d41e1485b81224da242ccf03034a067c77942dd8fc20b72274c4e91df1018630080608213035408440878116021c0468f1c90ab45ac2bd4065882e0192428cbeb281d16162c28583220520ee41d858b0b06448a41dd1250b0a44d2032c06509f248ba41cc709106f156c2ac803090570a4497748258b76183a1dcc74b0c220ee4307425f8e1e08aca06825e850b21ec41088870c6e1264142865290371a3421f8c0c903336e46cc85e31ba5205e2348e58902b2b7c0f88d2e90271f4c33d44e9881a0f8c2058f051eb903ee5d28dc280c313a407d8061106d202e0f183cf2989201e67c8d4b0882354a3adc1111e5d090e121875b159d200e5748dba8fff17742ec8d1a87330e6405c47f78fee1ffa400c99d027227c23ffcf771efe1b347be47fd8a9a156c0a647f79e1200023f9d4c50b86036c25893748fc7044429c47c58b02160c7e347af89c24b5426e47ab8b6246cc4908496844b089443486048f471a3445747a18c324af23cdd49d0e0622e23ccc5b30a8e176442846fb8e321e620cac6b10e8d04c6098908f0df60f7c1ed83d723b21e843d181950f361f2409c87c51eaa1ebc6fc88430b5a3ff23cdc1ff029e07c4398870f075a1eac09c87e3141627dc0ba879a8fc715040f885b50ace212442087b310d63d5430585170cba286a3d5ca211bf219742d68a4d0cb61e243458a46832b1e8c3d083df23b204c43d5898f0e62262c46d88dd0cba267432d8195132d1eae1ef8131076226023d1c6fb07be264c8ec86fb14861bec09887a30df628941ed83df23b2053c09881390f4207c484781ff0df6379c32d865d14c2240c480819514c91e8637d908f07be04c452f91d9132a291409c87310e1e0ec46fc85ad1ffa26cc421865d0cb629bc3d58a688f331a2c84a413187ae0f6c1ef91d90262423c37d879913e21e843f147e793be27a42da89e28fc71f8c6fc85ad1346277c4f494970cb6145c9b2868b13d51f8e398873317e11e860ff833304fe0ebc8ec89dd13d2279c4ef949713b6197c0f881750a2e08bc3ca8fed1fee27bc31087a08f330f6c1ef898482630f6c1ef898507b60f5c4ee86fb07b604c40ba89e68263423c37d83df07b60f5c3cc91d90e3e04c44f489e70bba1f8c4f989ef0fcb1ac43b547e383fe26140f88deb13be053c4f18f4304661f5632b910a8f33423c37d83df07b61f544f4865723b21e640f88aad154e2aac2da8bd08f3330b461491d9155e2ffc60a85b50f311f561eb83df0df6423c38f813103fe3fe2098c199032e4724098802d01c611ec2d547d18e1622323e6c5b900e91f261d889ac8f8b0ec44d347ab8d1620323d4c9e70f470ec44d847a1a8064e6a210c72308423dbc23d479f967a32e23cdc7951e851e665cc87ab04c11e560cc8131005a065c071847b02c91e2e00c94828f13145c9b2478783be073a376c85b10b21fec46a86ec8f03023c179477989fe183a3b9c7050e06058c09942438eb62ada11bc237048600c2075c0eb21151a9e35389dc8ee33fc40fd86108ddb1bb4a02476fa68a226a3b0c3e528d11d6e1f583e515911a8e72d87230e96191c35147459e1a21ac386843d0a2216d4452860b034a430a37dc3d707be17dc38f90e48dd753148e181928dcf07c484946d58e1a1c3c59446c5a4c6489ca3084e48d671abc34585f88d5f26ec1d889f08c8f154c3e58e5b0c8e173c282829f1ea23132356c3ad130d119623290dc8d570eb44fa46a7931204e450646898d1229dc3428a808d47078c0e746898d161a0c53a466d85364d7c179466994721a2c51e466587be0f6c9b694808cc74f34536465594de07c44ce464da25a173a324cffb06f1191e2a98e5b0e461d2c9ed81e3298917f672d94330c2517e64da83b113d517de14f8e5a8bdf313ca6d45e782160a9a2efc6b10f95175638087070f05172634594ac8b8704bc0cc459f9bca125a2cec68f17690ee608783b8868b1c4c1a244d18e2a1342258c4b129790b7634482dc8b131a2ca48451f8056147a15bc4eb056d07361cc81cc800f044400345878a0a1b122b1c08728cd15562a58946815b041405641878122061a2a2c70d1e0d150e1b4938e8a6f1cbc4bd45238d223102290c68f0da9147e00d93a48a3b1cbc7d6450b8d22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287a3aecb8f07b62ff238dd1b70d8612b463184df036204f237bcf3b0822380a350c8e307261bfc9eb45cb85263a0a214c6f5181d0186111813511790046030833f002234142e58d0711b219745a083db08522e2a30fc3dd0b972fdc32e83b11681004603080110957197415dc2bb13bd128e2298bfc858f18642e54011858e0044030833f0946187c255468786520a5230fc33f145228ac1ae871d11b20f6c3b586b10db2023462e86a1296112ae32e88dd145212ac63083af169512ae2a088d90c3212ac0ba89f70b970d5c38d932f0ec112ae54683af1571128e32e88d919662cec65a83db08522dfa250c71d0d521e1c59142c780c20cfc1ee83df077e10bc163869308c308b432e88d9101a21e41d88ec91695114e1d88b46885f23645b286931802203443c93310cba2c9a1dfcbff0cba0ec45a442bb876226a20bcc7010e0a0d8409491bd12a102363498685172901865108011067e05e4030808d057634dc5cb8c050d260b7611688d9115221ec16e42bba8e606a648989c4811b2894517833f00c20f7c51488d90d16023415d8175115e1fc40d442bb875a2a9a046ca29067e0aa40ba868b11b222a4457887b0eca471c3f885cb0ed61aa4046869707c61b4ca1a83bf127a1bdc1ad8359066618d431987db0eb90aa61ef898a80c30f6c0308a2480e701cc7d9406191b2150415482bb172e1a4c2178c6506ae0f7456f81750ec21fd469e861900c110be8e785ad0a822364454840910f604d445e822305bb3b2469e42bb8d16236445488af10f6471c3f882bb02ea172c24f876b0d521a5c1f1907b077e142437b86a10c650aee46c868b07ba243c54b42a991b234dc5c89473121d06a65df946882f323646598cb1196e150434588a910f606a45f782a902722b2c1ef8b7f045a05e2154c8d9296e22d20d4c68b11b20f6c4878b7e82f70ebc59d41799f2e32d208bc8a90eca12ac5ef931b25ae08c2008c011143d03f69988229065201ce16e887e80232884008833f00e61f9407e8443057503f6221869102f6045c69d40739a3e34cc3f28d350c3a1dac250868711b220c2034ccf302622e22030c71b10a500460349317085e33d46558cfb19e20cfc46c8cfd11661ec44548765111e21ec67b896112be33e434c8895095614747cb90c100e641ec369843b088a2e2411184a305520abc19080fd05e605e404b801100c20f7c0d48ad085772234691417b8886128454d846082f305e40bd91fa80d301a415d8703085e33d4655833f19ee33f434588d9115e1fc433c867f0d2e0aa45ef8b8907b60f7c5fa8ad102ea187a217c453067e23642178d0b1a0a341c30c8905121e2e2a217ca29085e28a44908d24885f110c46c8921112a34821e1c02b18850aee37f87b7085d07ce0f281ce822f2364a584069867e2364034871d16c212e42188709069a0aec67e8cf70d16045c4878b88822f33dc67c861919fa1a2c67a8cf10a8212e4218833f11b20f6c3ce81f329960f7c8e78ad122e216b409c81168577114c5b084b908620aec1e18d0b1a0a341c30c890517160cfc46c867b0d2e2f7a1e1c453067e23641e18d1f1a423f04a58490587b60f7c0988904878724841e1479d87b60f7c3ce43c38a82114c5b0871d067e34dc1e1891317210f0e25c843111b20f6ca6583df239e4c242d68408857719d43b540698576241c1e18cfd17121a3c19f80688787241c46c83c308a60cfc48589211a162e2c034c8d9112201a2490c453088652dc3aa490b92162e4248ec6bb0ed5244e46c890f9122227c54d859c921719f434b8d3708a60cfc46c8bde920f23641ed867f0c2e04c41ef890519ea32ac67e8cf119ee33e45fa8cf30a821a2c1a887192129241619f8453120a347c6808d251a1e3f0429f879c920b114c19f88d9120a241c6568d0b1a0e2fdc67f87a306a2151c9b9490791b21504221879d196e34f460289031a311e7646c879d18022b6c09c93a8920b0cfc46c8cb31a0a34cc5ff8d130a82240e1a893c280d3227c034867c90bb0ee43e542bb85761aa23cec8d911290f0e68f8d011a4a34847e0889485770aa41f182bb0e3a51dc1ed83c319ea32ac67e8cf710ba2fd21e1c33f08a60f0c68f8d011a4a110c48143c388a60cfc3ce8905195a0f0c5fb49058886240c65b83c31809240e46c88af112a1fc465a934d18011e762298cb307862ffa15dc31505760b0c10f821d0f390aee1f182a9067e236415d83db29ca2b2c5688adf154e4d343f887a288a71a343488d368077112c229803a9203028c27048ff88ae45042bd48d98e5a236451848fb896a00cca3e85d291b3236435448f58e061bf42e786710e8d23c638e854d0ed61aa497a87bd0ce2202c38448ed8e3a1c2201dc01708ba22ec0c8803a91d31c742de88e281e3005c07848e3802e3d241dc874691b323641fa89f7075a23641ea89de91c3005c11c8e870c4e20e246ecb45075e316a46dc71d2746073a46cc733141511260ed81af03f5111e2258576826f11242238f971d8e04dc11848d5824205a2464d38702d107be0f78e34918f052c2bc48c5890e42ca45fc61d207520ee29f84088d3b2e840ac4241890e413206fc53f16050376220861926e2036e9db9326819b1b0c3a3406b8e0e15ea034c6970b39019e41d8fcc80cb1a0c36986990d3a019200bc067123a1c84034806b09de) (ReplayFast.packedGroup 6 0x47a192c01724310c8e00b8f34862b005ca1c4043802e010a006c01700190b8600b8eca85bf005c3e342dd802e3c8214cc01705310b3e00b9374855f005c7b942a9802e4d9a14ac0171d0d09ae00b90e284bf005c79c4215802e3ee20f5c0170ef5074600b917681cf005c0734031802e00c20dbc01722d506a60f89446834f3e3c7ca858b1e7d011644588828023011400889df075a4fc44fb4187802e1c742dd885c82e7189c604415f8886287a094d3ff074903b634b86cd0e9e0f8c20940698d261a2c5cb404587aa00460348d05008a004419f88d900ca3424342865d1682203443c8d0707624cc45fb83db171501a603480110d4628a45058069008a004419f80ed025219740af81731a2e2d0c68a80fd18462e3411583db17f105ce0b9853f11b21a140468add1a762d341ed89ef06a204e412f417391b2203443c81730762061c0d38c0115b60f6c0f886871725069e46c88af1112178430d83b10b5e14fc45a8135154a111421d88b310e21c648b88c23069a088c1c1835906b616bc46c8aa7127a07c49b28261052a13b42f28325066247ea0c3c9ef1a760f6c9988b9482e723642d7853f116a04d45a68b4b151a186c38c813922e22c9c1a683830446308a0afc65d1a5a34ac5a3845301fa1d72094c0170e3a05cc3a594250252174407785590ab614a459184a126b2077c32e854909ca13bca98845e8253078c0c9855b0dd503be2e891570ba503b60228065002101a6022861f002e011400883df0e3a05cc505833f02be03b403483dd01de154c82a87cb1cb64e8ca1281b70d6e197429686c50db6061a077c08d01de118421740ef811a23645ca8b8d16ca186c29f835127862e4a034c069034e0f7c38e80ef0aa61f2c0be86a911b644b498390e481df02340d488d9101a210c1ee80ef19e6345c5fc822d0a4503be1358cfb156a2fd2076c33f00220114034815f034e0f7c46c85df0252197407781a9101a21e442180ed2662078479141a981de23645c48b691719069e1ee865d0945057e1ee83be80d3005c38e81731e9201943a58797284a01a40f193a30f4a12842e9855927e504a635884b502be38ec10f86fd062a04a2095c72511c504669f285d681df1a4ca0c40ed99f234ac1358d14813f1eec3a34069802e1c943a583fd0f2d0196358874711ea49e437f872512a23c642e84045944201a42618a0b00220cfc46c81a9008a01944b7896d1a6e34bc40a8adf013e2e5c3498891115e1cdc40291910fe21ecc2d68f3b052a424c196832309da1aa495583e303a208541e0409f95be23641ed8c050d4604e468c853f0b5e3b1c3dc88b51092142434287b31a8206b425a809709c101968c885ad035201140348a0b00220cfc46c809f28e62244459884d113e211c08c80ed065e2db45ef82950a12146c34b81f10c0207ac8e587cb15aa24541f1891f086a46dc56e80ef00ca1632076c33f002201a450581a9008a464404f9473023216b407688d9152e07c49b282950a121b343b594251726225421a843b088a46dc09586c322922e3208cc8d9171e2f7c34b87cb0b7d03b6a398d2915b22e440f8832f0529027e8c885ad035201140348a0b0022130c19f88d9059a0f6c35181190d161cdc45987b3108e0aa40768ad517f225940f89365212604e4a188295034e146c28781d1035a1114193809e81db0cfc0088069141606a402291910b5a0b3435184c307b6046434582a911b222cc4238ec7123e10d407688d9154e4d9428491b709ba1daca1284ad0d850aa646c875d1a222b5c09c93ea82330cfc46c89691a522b645ff93091a2607c41a887b90a7e3b1c28d850f116a212436788090f661fb420981ad06f20f9c1f490a281db04e41544045867e0f7c0228d37172e1a4c1ee82dd1809011619f8011141601a40d482df07be51cc2e080450df234445c6832f052a07ac1ef8b8d065e130c46c88af0e6e22a43f887e10fda21ec5ef869723960f8c1ee8bf9045a50d472282e1059e046407641378c321c647f7404583520cfc505806907be51cc00882df232216b429f88d9116a2a94022843b153604ae21a833f11b251cc4598847115221ec45788891122227c26185c120f62f7c3698509171e24bc4968333236e2e54095944f17260abc41487c3101e04dc3ac42df87be51cc46c8d2917220cbc5b68737116614243f0884705be344c37cc28922921d5c3e542df87be2e442d7891f086a46dc2728d35012e0ab416f41a9835228ba214c4b50ba506a60088a290e3a238c2dd833f0852288c345871d11c616b40d483db0a7e23644c593ed13bd06a634581a8885300440348a290e3a238c2dd833f144614fc345871d11c616b43b5942511b210a2350c2ad033510a634b907b154a142421a861303ee1c6a0acd3e50b5504f609e85d280d328bc514868b1416004419f88d90ed61a5c3508891113e01a467881591a0501a6a5b8a0b14521dac34b833f0d1623645ef86f900d21a2c46c880d10f2110c2148aa48df323643458bdf101a210c9f48b8911b21a2c406884327d214fc1ed8cf917ea186448146a18ed61a5c34588d90d4216b42dd879d19e233fc3d187f11122227c37c835117ee0f6c2ce8b8a8df31aa41f186f911b21bec683479d8d520f8c34588d9115e1fc437c8aa508861e7467946f98a7a1be488f85d08f3b2364406884327d2)) (q (ReplayFast.packedGroup 6 0x21ec22086330dea2a9255cd30f1a852abe2898aae956f144c21e87aa956b14fc552844114592abe21e84690f550b7e16f82a9220113067348f4508a241a457e8053002e52e405580d3020a13048dc44bb8ede1c949f88747027a141425d80ef005a064a556ca77117e29ca555cb0f02ea36aa553cce71966333c54c8ce0953f12c4154428f8022301a02fc28f00bd2a5e3478a258d3e2f7a50ec7331c05265620586d292f71a6c3528ca292f314ac30a496f86361d22035c06b070525b61f7936a92d339a422894b9049a005a4b2c36306c21914226845500610f36380948b079a1d224b0caef15ea11a4569495f8196035c1a344db8e5e186c26d47418e8229da4aacd490a2a35b24a6c14702860b7a4a4cdcf1b924a0c6e849479af235343d08d088ef71dec0a64801900229324a2c51700e1250e2a08da69283145c6a8493b8022343249bd24d07a524be5d99167199d22e655d89848f8722e47a287c31cd124b66ea832f17b124ae64e8c99193622fc640492988fa10ac2bb49278baa3d42210c42120fd103e389840e85eb1c0c17a480b8e02202a492c68b1e45248e187918a905700e441545d58e463dba28fc02d0a3d10c60088d38879b0f342ea42358e6208d202fc05f23c90bd621882f492431a44a2048bf8e3222fa48ad3d9132d244e0288afc921f450c87d86cd228d242e3de84bb01c6055497a480b8e0e202c2e84907888210fc51946b781c61ada482c70921da15cca1149038e0e15442a78295070523762f7869316e1236e2208c689197110421f8cba80c72b3458b8ac71546018c58d410981ae042245ac7071ee20d84094811b059d1e1e3c3874a8e8329d43a08a789133151c455488d82d651342a8857891171a6c6e6471b94f20fb4500435586aa1c6a43fc7030e0a1bf409981e50e9521766288cea90b73d1c77a8e6f1fd121566638c751ae6459c5d440c1818217746c748518886431241cc72d0e5e329a350c3570d4120de399872f19d1193637e864c9063113c018480b90161d2a414c1f11e4920562ab81d0901f1ccc3978cec90131bc42b24803887a355a3f6c3d508011e4e10782768c8319043c947e98e8e0db42ed85ce8c9b1c0c32687468fc3034c1a347db824a05323e7c12d07490b1638282c48f8f05f489687ca8d730fec35c91e28477154411d44d191961342125c72d0e5e375a11dc24b047600c23e1c6230c4a04a2007c6fd0e0a1c0c162812102d203840f2800e8f73128430947a5a0424d8c33d47a382c60b12007c62504ee003a3cfc73319991e7639394148f2f26640f88a6a8f2715bc384452d88ae0b7a293c52d0a4e039a3bdd1bf02491dbe39283fd0e9504e609c8408816702cc0894761a37e4d523aec40d0c0d0956017801f04a9152639985488eb302ec158471b9006368237dc21f0cf91ade6ed8687a8d64bd2324c54d0e1116361fd80e6825305242c640a389c2173c051836c818f0d9499d8129018d187e3c980e68c03526c2bc45e5865a15ea2f0c1230331177e39693e68b1b051401845598bd6151c1d183a707c6055c3f445498e5e338a291c5432791146e29f81390c92159a255c2a90e11086e1f788990bba05d410d42d98b6e0b62222c5030bba17ac68843958bba48ca163c1750edd01a603494731a6d074e3cf83e5167a319a046d00f0591004600893f1011905ee3858fea811b114c1ea801080e7026c23d401180221c7428d817b00e6153428784ab072a0aec8e7835d0b7222f40a28169058901ce008807302f61114514851b0956023415d40fd8762277a046d1cf07ba16b42dc87e5011a1c2c5058523058e03f40f881d310d62894a238a2281fb2a5c56e80fd15b5148e46c8b47168a2d0ca6393d482f7114c008871d02f6143c0e742c7971e34ac07e8d2c82f728a428d852302f60f7402082c68a474764008417b82f6311a163ca8d168a05d4163451b8cba01ca255c07307b612aa287c6a903c64bd2163c70b11b22ccc5a18b4b0a8e0b1a0d4c3230705045ea46874880e701cc8c840ed917a091c11c81b70af101ce03993f107aa114a039c0110b7a16e42d68a29145e0044039898b0e161c7446c868b144e07c49b29093112222bc402886b0fe21aa407683e317be143c5058117035250d40b8817525ea28920d4c1a911e20aaa08bc3850d1623643858891113e1b4c199880d10f2220c1b883db171a2e4c30c8719112a3e5c32880470412045a287c1cf03c64bd4287851b0ec205d4512451b98b2176462d450f995e176465844f5a8e2184a265c613098b51c40e744ad83ba05b2250c0d301c607ea230c0f10d0107be0f78e39098a132c71b4189a7ba1d2a09bc34905e501ce1ec8a2f002228a42228a0b08c20d441ef868b0e161c7446c91d9144e288c47b89c509420cbc11680731456287c09b8a2d0a7a151c3e781891449128e11689c48943236428a8b6d138911861ee89de831322ec25a818901e2219a155c2ab0ed5114e8ea89de87831c743b594250782073a222c011087716f48c8435b86b61daa217ca9f0f790fa60e780090e950f9e0f285aa8783038c36143bf820602c20d4cbf917f606a45534017802e21521dcc01710b50de600b883886db005c41b435b802e0ee21acc01710a10cc600b836c865b005c27a4237802e08da133c01704cd06e600b81b8864f005c3d2411f802e) (q (ReplayFast.packedGroup 6 0x2fd24a4cd331a6e10c41408c5e927718ec6208f970886201a497c33f1a0e342c49d828118ad223e58a8502886712dc2194855998e35b45798d771ace086c63a47c18e161f446bc93ad1afd1da67579125091644c23b1ceb1223a1244899456b8bde31bc62481d310ba1c2c2208f2310fa21e4423856b0de22032105d041082243ca03bc03900ee1da43e082311fae082c85687d321a907162d38cef101a224439b88a9110a233c3fd888f10aa1d8c6998d3519662e440e28d368ec717bc35f840112562524553892f22ce16c45eb8763226d308e61191a112ea2f6c22086191af12e7e70c833f1bb2124c70849478e16203461191a110f22e7c4a34c4998fa0fac1f68c4899372374657885c98d340445c84b178e1a381c58b8d7296271d146118bda8e8b1c2c406887912ea3b2430d8b131b7a251c3a28d5a970f1c344aa8e16959f074c2f7885d193631a24b8c6fd038d026639687331bc62b3c6618099170d24d64b889351265258e33f89630cf1336e12d82dd10cd335e4e989d713a248f44ec4cd38d265382667c70b0e1a291a666d3130ada2932156c00b080207fc6d88beb207e434c1568662998307fc38589151be132fe0ff872d28aa37ca65cc0e1019e313a65bc703298206da658c693195f18644ba4035a01a40fc7578fcd1e5a00d4a2a4cad940e280c500923d141119a6334868d0d2229da637c68b0d2231bc6b183ef1981011652a804514ed32ae19f85c898d3186431987a10882232c1f28c68993721ec7064c99a25e3ab424591229917023c048800b1df2237a4cfc40103fe002c5f58ef9131e267c4cd89892152261a632d1a10bdd31766d88eaf2236121c8924c1981a209f23f0c0e50fc106866d881a0972f2e5c7564a1f8a6210040e98a1f14422d345148443222d0b3e1af82cf02fe30624bac70b12e9214623d87771c12039437d4395867e23645108b4d138a28a450f88511315071e9bc86788343108c8984035806a06841ca81c698a3002c6284c5b81c2033c1a3447580161a5420081ff19b206645f58ef9131626744cb8423065e11d262cc4011712090c59f4c539d5a121c8914c519b6244d2627c3472965311e86c82a69887002c59f4395872a264a340c47f279e1a02620c63b1d92110c6ae4c37896e1ef23dbc7230f6d30b63478c298d16274260cc70517f20b3a606c7310e66334a604c7310e66335a602c2c312d50f9e380870707cd1066389841897fb53041ac4bfb8c4e25748d286c697f312cc33f419b855a1a940cd4bf78e161c346ba488b8d32222a5d1cd751ffa36aa5cec73319cd1a5634a868f0d1a1a2c5ce469597462f5434a8d5697471a443498ba2818303046d785d91b392fd60608dc097e325ac2d34bef950a281ca568a1a97d727044c189c3139e273410d89d897bb1a3c3498a7697b734d469d8d41247a350a253c4a700292f4e65f8c6b1aaa2e748548d5897832f045ea4bd1991e336c6db8bc71e1636ea5e0cbc11939200e4018d7495a72b4c6a04bc19ba635d46e790a919c92efe5b580f0976b2ed4148828b20c52dfe8fc85aa8b4b11ec5bf85a4976f38ac145885a976b39ec1418e88926324c45da8493092a43e25dace9f091e3a62498c9311d412e6653b844114992e5e897849122312d7e02d8b5e902b4f6c6048814967f2e5c59f8487092244825cbd1171d4a122c8894b899cb238ac2438efb00022e240d08f4c972b47bc1824b939c863e4c2438f98971f13dc2768ebe971b124424590f492a7254c7244b8b9f3a53547c84b899ebe121c7b04b7f81c647e25a6ca2f143e14545134b3f9d4e120c7554a37a8e21182211c42314de144c51b468188f21a02449c4791f5e224a58ac38f1573393c59f8e551ca1147628e8a2c9417140c1438b4d1d3643fc2418e9893ef2c5455c44238a22145c51e431788b2117c21192e70c4e19fc18b83d5058517265178a2b14621a7c2e444618a6a140419280d908c11a067d786808b93282c51489f7145e1724518431386263f5a4b5c0050cf5259e75d92bb1d85236e46d8c6a92c70c5c161495d8cf619f404a80f092b3016422f4931a93e443248bc96b12c62564498891712ba259a5b8c64316bd2da65b4828705163a825b4ce8b052642825b2cb65071e0e2c7e54b659de242aa462d099090e426a281c8c50a052ad67ea8a5914962ad453a4b5f9ed6117a5a9c02d003e05325a8c29305220a2c82f47ff9cee39ec2418e748a072d447444445888a140c3ff8d3095af34bc56b8ade96a33a0c2418e84969b0a2c462c8c50922122c85748c5918a42e25a5c037006a00025a1ce9909063a6a58ad2b51629147628e8a2e967f12442438fd881871a6c18140bf818602fa59ec70508652c867d7876a955b51243a5451d9456271428e8a28941f283c52e8c4b0d41283e29f8b0300891076289841c8d431a0c52b89cb13f6283c30e86990d41011655689d114e6011450a4b17998e0ab45d44045808a071258ad3931a892ba61958f0d26692b6634c8b14817f36446e385eb017d2b5e65b8d4518ca086c69240c39b12030c05f4ad59b7e36442348d2e95a735146858c65196e42a45cb4ad188d2119a566cbc10dad2b2e38582329593345c6848d431cce34b2563ca59145a16cc53642fd80b20bf4016814c957f33bc457916d274e324c6de8cdd12da371255dc70d1152) (ReplayFast.packedGroup 6 0x312446e8ec90882319443e872d0de2211c58383e480e30f541ed8035047201ec1bd824704920e04111840107ba32dc0388435001647643ef81ff041a0d5437e820112c611144c584d91f1a40fc0d28f2c86ab32fc1248cc1233e0d52100c0770dfa258c26a8db104010d560ff82490e12185c31989151b6240fa106c1ff0802083481f89150d262faa106c0bf06aa1a3c5dc420185461da203dc035049208e411183d508020f6c1ee85310d2a01ec67782c90d7e08341008459170e2c4c5e0894917a22c5428b8bd3087a445a100c3d507ba0f6c01a824900f60e0411c824706f608043c5845d036e43b43948578841b326c2f7420195ce14c42bd8ddb002e153c2a8854b03320364100891709020a8c62c407b87b600d4124869507ba2b9c298824704720e0411183d50802018c038800b01322e1c406887900ee31044a4893b125d01de428842d0c4e1a02038ccb70af5018e22e946505ba189c62b403580c62dac01a83830e0a259403d80350706018c5b588b50d7e1c0438383d507b60234677836306c210041ee85a7041a2c5c39585ad00ee01bc90682a5053a0c7c23b8435009e45943f982dd1df2138440688910a12207c44f849d15ba2b7c0388ada88ef1394271916f02160c9203bc03507061c040318b6b116a01ec35f83d508020f741ed8cef041a1c1c0468b170b4e0d8c1b0837104fe11dc56989f71122420475890d5113e25fc03b447788ee1cac65c81930b7e059c2e8899f0b560154959447799de083439585a719de22bc8b68cb9032610042d38cef0b7e059c23b8e5b0b56267ca0b801f002508369b7820c80f700d41c183610e0a018c5b583db07ba0f54167807b072b312c602867b2806311a03dd20d009e01ec257434795762be20d0c68b0d262a8a056c8910812227c49686d10fd500d601a839500c60f541ed83dd0cb607f45a982ff0b7e256423a8cb9015a1cac0aa86ff0ba102b62008c50806b0e5403183d508020f6c1ee827f0f8605240a2944d0342169c35f83470016330428e856b20fe15d43958711006a1ef497d8c7d19322b1c5d285b30d42296a01ac1ff0bc22f5c6d880ad006915ae20082ad22de52240aa92f518b90d1e9069225232611d427080cf01a6112c2b9815507e506860ff8b6b080203c40d0800b068e483491282a509c212d46d89268868f07fc1538b0d28060d1c0ac8bfb022213ec2ba8e3b0bfe2f5c5134537a80605621cac37d00c60f6c1ee83d523b2196c38f81ed16a607f41ca862b0e121f6c2a98912872b11d45a9941703fa0c6c1ca4475a41a4894272439599722dfa18dcb6b0e0606e4602805101a212ba106c1d30bde312446e8aba83431f4c5df895d063625aa0accb0d068e0444272406387b60f741ea865b0b9206841c187070e020d8c39584750b7e1a5467784010a622b3c5c388af0fe245b422c872b02b2018c23b839480c707fc200920d25a23be40314159853e0564106406383fe1afc200806313362b6410544778b5a1afc3b1892d15761d0450044758af642fc23b85cf08e910be12181d317ea205c42e41a18b920f6c32d86950a620f5420081350d6e06842b58b87085e2b4c56489c5129227dc29b442f87ba0f5432d8135034215ac22c86b7172d0ab659f847f08fa0394069802f189d06862e4865b07b6147450f83dd07b61adc0ff85c90cb614c41ea8401034210bc6f685770bfe4d0c16482ad14252f5e6d887688343287c1ee86b70b9214c41ea840117ae00bc48581a097af15c450f86b706fa172432d853107aa1004394870927f61ef40d04a1f87aa002a35bc37d0b92196c1ee91d91bf21adc5a981fd0c562df22e4c3db07aa0f7450f85c907061c1c380870506c20d8c3958c0501c203940c985d1172a15ec2df4b878e162e1c5fb45c987aa196c2e48bd7195530ae1ea8caa97af196c2e4845907aa0f7450f800b172f14c42008b97005a11f42df82ff27c52e5e2df82ff029a012c5cb45c986fa0f541ee83db0cb6287c0058401198217240a4853117ae00bc314934308fa2cfc14e91930442034406780d317f6087c0aa92f509712f5e0a281490ce653043408c05025203440728c3723262e5459f467381e219cc049895c943f0f6c1ea871f085a1adc1c187070e0a0d841b18bd701c2059c2d546b787ba196c1ea91d900161c7c35b86f3840a012c0a681270b551ade22c853108022cfc50f44778de61adc9ab442d9c12214421684770609085e07280d312d60d1c10b82a68137026c8d28c2a99bb0db42e84cd18d7e29545148a6114ea29dc53c8a7311164e5a663c40d1987412482884871cd50b56866907705aa3c9a625cbfb1896313c18d82a69967489430a4355817e030491e8354992f333c5268521139131f6893913309163ac2327c6190c9e3aa431a4b15998e35dc6b98f11175124b658a938d2729066e6bf8d7b1b06332c5d7861b0335199e88e9113219a445487490a50cce192c49647eb9afe35ec3f58d8298df35c46bb869f1ae92cf63838b3c8faf35146928d2f0fae342a552c24904b5158645488a5154a21ec2b04bf98c4e05fe0bf8bf887cb337c1f28c9698af0c140728c0497f7034406986c68ce71afc078867301ae2fea0e3c627038d312e188834698830a8c59f4b178e162c5a5facc4b19a12f5e32e8c04962b360c6be8d80954f1cb495240c18182)))) (q (q (ReplayFast.packedGroup 6 0xf961f2868b0d262e121f2cb830d1e33921cfc15502ee13d21cac7310de2159c662435591ea1f7c47d8b2e861727347fe89c885fb1c2ca5842d581e21922120ce631fca124412042c98a761672163c0d117f61bea156c4432772303a140c5750401087e7e28e4d090e3f1a0f3c72d15750716a0d842c809f013c7f3415f9442057c51440058cba00120e1c6930d162f320cdc1dd078902665ee8c2d13ad0116035857b0472091c65b40358c5219ca002c3db006a0114002865b00da1472046c5bd05f901b632d83db07aa01b4046872b0dfe1c042bc8098811b01b432d83db07aa16f422c808d01330e0c1238232811b0f6c1ee83d50e0e1c043828361043d01b61c0819a800b0f5402280350cb600141c081c31955001602283db0cb614741ed83d5006a0f74036872b0e020e0c23b872b0dfa1c041ca8217060a001433d853721b20afc30a918b054d01b601a85bd0cb630ac022c03507aa10041ed808d044608e4124824706f6079c0368cef0b4e0b24847839f162e011428687110e52308c0e2404587aa0f6c046824903ce00d4847839f08020114151809904371de423f404587ba00d4847804529121ee423f404587aa0234124806d006a16b41ee83db03ce423c1cf85a706f6091c11c838108023104284860d19160114106872906da0de4096d3fb0b9d01b60f3808d06f6091c1248239006a0f5420083db00ee08cc847839f00da0a8c04cc68107ca314a036c3d5080202341ed823900ee0924123837b03ce08cc01a908f073e31048f383d5080202341ed823900ee0924123837b03ce08cc1ee80350702423c1cf8c410c1a16b40098223191604b465685ad048e31040098509049208e411182970e5201b404c8a5508d229ca04cccd717ba083486783790132185c4ba420d99b22aec64b8a49149e1a7c526412d873e01dc20093df02d604b40b682c70ba203840718c5b0d8e3014106861704360a04579421b8c6a21f4423821b12c2110495c8992846714341aa845883cf02341c080350b7a37ba0e1c5bd0af902b616e84e0811b0f541ee83db0cb600d484781e707061c1c1f8839f015a1c04382836108b2087c200808d162e169c67784350386011210fc867180a135403d41e7806a02b432d819b03cd08065a9895883cf0f6c2d383d519de423c21a80450e16070e8cf81c2808b011453a41c3a1ce3c8c53d419b8cb60f6c1ea819b0ad611620cdc3db07ba0f542de84d90e561bf430881f512d6462c62340ad806a423c32d83d508020f6c1ee821f19de1afc2d380ad070601ac383870106c60e7c395808d162e08cc906829d054a066c8ca860d2866128400f84e50ba211fc1f986670402200c51c843d0559066e90685ad00d60e7c2fd84010c26042c0cd82d5055a283c53a419b87060d8c0b5806b073e0d3438384010336079c0de81c328e2130c15684411f0a3c9c01e9034855b1afc18541e7a9121afc18f81e71df2174419285e10ccd066e2d38cef1576066a119c0ad070600d4847870107aa0f741ed865b00d60e7c10f84010e0e023458b83610b4e33bc1568cb90a12522437585d1156a3344119892d0b9102b601a826f07aa0f6c32d8035211e161c1cf821f08020ab4a4480ad0c1a1cac5cf87110d0219dc0e24681a2263a9424691188cef1afc1f28441125a44da056c0350c220f6c1ea8401006a423c1ee865b0b0e0e7c156850906fa04d410f85a719de16b40fe8b53059218ac65c8b170e521c24092853d0aba04f424f80ac861727245068a4f1e22292a10fc035211e196c1ea840107b60f7410f838300d61c1c3828361073e301406880e1280607ec0de830b241a3be42e8899d132e17842ffc5ff2069178622085e115f62bc42f58aee8bc311042f045ff882243a22f0caf515f6258419b430b9896204c153421f806a196c1ea83db07ba0df42c3821f04df4894137421fa11e0e7c20082ad0bc217fc33e90d9043e0c2c15345ff9896140431483048bc31004847839f055a04d400284d709fa14dc38186fd0c5219dc3958cb90b5a05542e88cd9199e0b542ff88af22da178455d883b14a917fe5ee8c288bc329249b58a4e85ab275c5cc82d48b9341ec5f745378cf614dc86c853502220a9a29bc67b21b214dc153439f8bde217462488dd17ea18641cf40058ce2001462545878b7a3812137d2210c2500162c3800504de08822b5cbf912b113662ba8477a44232ca216c9030af50f9624984851d4d0b1e5c4860d1f15086e81b841121d5080621f88cb0882236c5708d4f058e351a03dc1f50c2501c60ac8475054d00d61ea83db07ba00d4111838104720924123807b16d601c4164821b04020f942008b170d7e169c6778bc112922c545e885b5122a4e9a1f2c5a719de308a10dc017036e476421a85790b5a002c2008cc10b4e33bc4548891110e233c10d89490e8224aa10dc401198233bc454887b0c723e2430c8dd50cc62afc5ed407180f600d41bd8247049208e41c083db07ba0f54038821b0a1a0d5622f86fd02fd086e111835511b20cfc0348949115221ec10d90cf002646da10dcad71f2e2b6c65a8c611a4234fc10d8d2a86ab088c1008077080231048b78013095e433c0688bfb0222043c0858cd9032e30145c48617041a25d442a828196162c445608b0f0e1a0a02106c1a104162c2c588869f161d08060e985ef10ba) (q (ReplayFast.packedGroup 6 0x6e429880b70e161c345fb81ef899e25546fe40b781621c8c28585c90372204c3db91910b5a07fc00880b724c60a9415183830e0e1c144338749097219ec00f86970d7a464c06783ff0d2a13a40f7830b068d02de05887230a1617240dc88130f6e46442d681ff08b20044298836304462b9c150837b022605cc23d80b686c702c4391850b0b9206e440981ff08b2004429883830e0e1c141b0836310ce32e405c85a902ce0e7a0dcc7230492188455281b90fe517268ec80b08a17423c05844cf8e161c349f08af28997044c05b44bb9aea35b44aa8af31c364d92230cabb0f8110ce2828746883b10cc01840b79712090428580b70a2e144c571432386161cc43778733124232f2185c70b15762f7c83d8b9b15662e9a0f7c69507e2227c0f78db91aae2c3c4148bd483df1b445ef81798a2e2f1a058c179016212ec0f742d5921646043de41ef816205e40f7865d23221c7426585bf12161ef41be918083df02c432d865d23221c7426585bf1bb6143c34340b182f207bc0ff80b107b60d7416a94a10cb619748c88b210fd214c414e829b002216fc2ba82410226108c05b42d581620d740bc88bd04920a5c3f440b183de31e405881ef03fe052432d865d23221c745908531002215d418591930482108c1ed80b78822103487f80b7167d02c60f78c7907b607bc0ff865b0cba1c745908865002214c4409830b0162107411c829705460b54a32878b06f60c8a20ec71d0cba0f6c1c18361017201ac96982a7077f02dc35441ef82f2196c21d871d03de0d743f48271052e07241c1439f854e0efc16a41ef8e3a197426541c996a61d020bcc1ef18f207241ae870107b605e42654379932e26644c68619083907be0e4880b03dd0c2e06781ce85ab2e24447898683df07241be81c906c21c14380870707b60b0c1bd88670cf601ac35d91ee83930f6c0e481ef05aa0c2c09a865d23221c742df864d073e1dac38486970a7a174c24f85ad00221a541bc8a4d14ee28f44518a7c86f30de42898a3b147228cc216c0dd14690de6368889f0eca0de4385882f21ae206c454873319750de6420882f0ace2ea46a484cf15e50c2e0e483830472091c38e864d1e920de216ac249154a509c1c141ef839207bc0a281490e3a0b520f7c65b03921534a1e83831bb6091c22e41c987b607bc09a94a1085a07f45a9919903921d3c2e4872505861c2430b91910ede23541d38297053a0a6c2d680110d2a11842d68ccf055a0184459880d113e211c43c830b22d238bc28984910c6628e22e4c42d03de2d4c1ed81fd03921c748c885bf09971e1c265446194ee4c44319887d108e3332156c7310e661bc46068cbd055a3312216c1ef07b605140a4865b085a1c9433b85c90682065401380930196035449a895b013607ec8c8829d00221e2c23085bd0e8e090434b89150caa2154473442d83de05240a291910e3a15c438480f10467530c35441ef87b6198413f8383044608e4124824715ce232c392867705860654409842d239e2c841518297046600441a083a30a461dbc016861703de176e3988733142107be2df869503de176a285cb0515f22bac2858b0e8bb725d453b41ef8b5a25d451c851303de2e245808af30bb61d520f7c4a103f6183425c80e90a062e2c74a81ef0ece4d6a216c8cb0706092414b8341004a519421648cb87b60e0c57382470492088c15188df0cba464438e8b21046616fc2d6801111961e1c5c4898d1326265c285898e91bf0e0c14b843b03fe1c7443288130ae6530c47788df123623ca2b9c383048e08e41ed8903026615ca08cc7230aa6073c3a585ab03c6046243fc87f039d241677d8f57000102e613e80b912dd237648c86129197065c0ed84f491471864156474fa8462a92161c2c3237a1af43a748558e162f7a3a4d477276a1d22409c19703c61d2a32cc4231699085e57e8051002602ac26e80d3277904a61ae8249117a2a9431089050e4a016432c94bb07ba509c110844f02522e540699193042d200e87692b08373016431094bb16f646c40dc8cda8fe71c8c1c187070d46219c3db91ee8fe3006435b444b8292051422547eb9712237a3f4c72506821de68df85228ed343f49fd817c8ec704241b686a08e8318ac9c442dd848e08e41ae872717fa0e9c1d1862702c6042414a41c788ba519416e81c688670db421945db887a110457242bf86ba0f741d3928b0bb5088645e8145029203c41ae83dd07aa1534a1e812904e2088415f86a107420a7c97a47118e061a84a0586eb853e174235bc02908be506a0bfc0f102fe00c2102d0d9237a500410283a08d434f142e844b7806212dc1334681829205142e441c98d6207240ca86e10dfa50044a841c9832a07244b8467981aa0424a6081692815176e1ae83a3117a0f5493d85da8cef1c941fd92648ccf08e41b6943d0529176e1d38205840a0a9a2b9c0f10062460433c867f0d7a0b0a225c44b0c5600c43848573283506a648180170e1246fc0d4444b8896460401045c98e4a161e0788709294a09c40db42d59e7a0b522b5cf490fd10ce61ae8339096a0e0c11c88a312c514ee30c8650872b159c57a8d6919923d546b7406190ee210444886ef0e66303431a8061072914de5c08bab235a2ec226cc36d0fbd11de0d0868b0d2605d45e143f3a7de1dbc05783fb0bb604f21f8c6951121) (ReplayFast.packedGroup 6 0x5e6345832f0da2145c3858bbb17921cc4a58413f83fe245416a8179006f408c8148e611eb611ac01b878d027d05e61978179177a2ecc54e8b830fba2f1a16acce51b962aac6cc84691fe505e61978178858700d4037835d0cee10ec49c876f055e196c0088b210e4219741ed82c3117a07b423a815909ca0ab492e841104810b0e01a865b0472091c15082a3062e139459682bf84821044156d0ff04932e345a1406f87b601ba099c0ab095d01be01a8bf9000a46442d6865b00222c8438e865d02661c1c382836106fa0dec4338095096a1d2445a85c30cf616fc34b86bd0f0e1aa41ff8cb90c2601bc90685090132176c64b81c7088230f20e3c99714e6205c52a4133800a197401a865b02660064a0d8b6b0876117a099c0050e3a464432e8035026616fc0e38145029215c45df8708838f00148c885bf10ca1c7401a89030ae61f7c4094133800a1c7401a865b08760d54099838103da07f48cc81c70e12138c338876a8267001438e803506aa204c3c3843b10ca196c0088b210cba0e0c11c824705460a5418b82c30266026466787030cf61a5c35e86a907fe033c0558b89131226744c1873317bd059615784e082430014393835d006a22f415f82710ed21dec5a98059122501de0fe8727029a04841d2840500ee059204dc0050e4e0d7445e809b0472091c5fe87030ce61dcc0cb822182c25342102c271089500861ac803102fe4fec213802083e70f8c3c841ef900619120e4c77306b1071e9068b0d00a20a9c60c80aa83530a2425885530c564f6a01ac3dd006904b639186a907ce073a05ec721052e4f22058c513128100d61ea8034808b173c9fd8708806b00d4058800506ba1c8405e8045025a061413981298aa61a842fb8a04817b02c400287210cb600d41ae81a9017a0b5409482470ef504a601a80b1000a1c841ae81a9017a0b5432e865b057e09c413991cf16a616fc3158709025202ec90884f5119106a6058803503520e040e380050e4219741ed82bf04e61c4403141c7800a153479e943d028a0a5411041a9806a02c405ec00506ba1c8445e8239048e0a5c05e86eb074d058e2188b89162104b6002835d21fa154c45e8239049204b404dc00520aa22f412382390e4e0d7416e88e104e6058c3b18a04808b02c40028727006a0d7479e8045028a052404d82d4808b0014022807a823311a432740bd86da042498e409b9e7a00143338220806b02c40028035013602f40fe81190cb62d4c31584bf0cba423c1ed8695294204d466c91cf275e16b429e8409125a291c3e0870b128e18bc0d44185800a0e0415f4119817a0e0405e809b006a02c40028b5303fa423c32e83db0cb6528409a872719b20afc102827300c621448e786170b5a0a740c2867d0972038c20281190e161c3466094dd14f104662988695026a1164454887b02320c2c0af41858c2e14c422c8697225a06a43858185067d06a6298869508b20fc445988a910d6211c43d811903524c44191815e835314c422c8915174628e40c28f4f1a5104664528633097502f604d865b08b202c400280350e4e33641ed835d117a088c123865d211e02f48e7866f03fe14c414b82a3128e0e9c1d189150b320f8c53c824117b60cfc6348d328137476401a407b86ba22f411c8249048e06a201ac0b1000a00d403d809b016f1c8432d835d03fa072204dc0b1000a1c8403d835d028a4f24138825d029200d41ed865d0cb630bc66c91cf01360a742ba85bd0a6207fc05b89150e16198ca2a889111060d143cb40b78d7e090422289f720b901ee01a80b1000a0d7445e82390492091c32e8721239e0a5c1d383a326fa04240f281a9080a039429a807b0b7d00d608c8381016200141ed8119016e0d7401a801d003e081432e91cf0e4216fc15f8273038e51c446a9406838f071c33e87b90971071e3dc86c6806b02c40028119016e0d741ed865d239e1c8415f827300c600d409085bf074a04a68e984f508090466058800506ba22f412380bd8e420a5c1d383a305ce079420280e5063a257405e867c816f19740588045029200140a2867901e200141ae83db00c61c84291406384e209cc6024045800a0f6c09488bd0472091c02281c700c502c61ed865d01621c8c28580b70cde196c8c891d90022116429885ad02320d743518cd503de1dec0fe8b53009618ac5be830a83df02dc058865b23b2046435184bd19aa142c2988459002219bc15688bc823302c48ec865b016e1c8c08c81ef07021dec0fe81b9809606e208cc723023207cc35441ef8a1602c429891d90cb6116400880b70cde335425e81ef055b088c5738745030b07fc51c891514ee144c0c2904683df02c43918813016e142c32d91d90afe0e0c1b080b9037201bc9318cd5232216b4008866f03de335453b931108c107be0ff8531055a1c2c38681ee855b46442d683f1103a108c1bc849b1c0641ec24e81a329ce216a0dcc72302e732e40e740b7816e02c432380b706ba02c4285812923b207fc8c885ad0f6e05cc23d81b908b2004429888bd04462b9c15082a30d461e5426540b78162172439191910b5a1edc05b8b5308f60d8ca1781b996a611ec09a80b103720d1c37782ac86c74c343544347816206e422c80110a1614c434a87230de60c2e0ff8241122a1e5c1db8abb146502de05886a30bb6142c0ff80b10b92))) (q (ReplayFast.packedGroup 6 0x1f448d094b113de08b45ec411b823606a216bc40d0e850b5602488bc859f08b46ca40c78e4a0fd406342c587b22772161c69707350ad612e83a68547211c58340698ede1c940344257804e006412b429587ea4cea139c0930f0109c6015836704e24f22108c211054d099e160896a84c312d43de4247858219ea10ec21d212900d63498034831b05d45bb40559eb214a425a91b709c2015405382ef05d21b841368267031a047a01dc54d007646da0e6c36b039908e63968b9c844304c41f0421d86e625d2028c76f0e4a01443a3420d8e5a32ba100c2012692286a105c733195d081621f8d06840329f41c889d683df186441a41d3934627b499889be82bf241c0af41d1821614d20e6c62905ad072610e83cc838b141417a41c38a9e111a0dcc0910c3d028e06580a2835301bc99941a18e621e620cbc30f0695061614b866c82f306743534173a9c6334ca6f4159a1fa154c0ac41638e8e0ad43094161815e4fbc30983fb056902fe42080be82b30e5c2d541498e0625342bd413f8e060b1209ec54b0f3a115c22782de825315340948648826f07741d04133a6be4f2c1d1412da8e2064a094d4c50ba1013625a804d060a038c09e4121a50203aa08acbf503a603ce234885c81db12d471d830517f614043d740bf9012224205bc08f0196470204ec62103dd026e59180ee812f0f0c8eb408d8d1e03ca03dc093011e032c06b813680ef52ec0e8825a80e3009c014862a80df001499f406d87fa1632034c2af07f61d2a031c9bb0a2a26aa030c67d00a31af435d80e68097227c34e40458b6a2aea01ac22912e9008664684c0802b0ebc4fe400587ba0f5400280450042012c00a871f052e0612002c65b00420114002835d009608041ed80150e3e061486c827316a607f432e908f006a04a423a81211bf20564a0b896b063616b403b805109c61394257849f0ce214249be809919b2080409a8061067e27145b687d680c302640ff816100c2083453b4061813233640b18c6f14f2102434f89428097476400a4021808a00141ae83db002a1974847865b006a026c45e8239048e1d845b58020808b01141c080152322476402281fd00960f6c1ae8677006a196c5a98281026a1974a0b807100c20144031406186ba06a4272850904ba464484791d9013216b4354876b07321a5c626853d00c230245fb8a6f0caa3cea030c6d1113e22843d6884100c222141ca86e30dca1942031d3810299012e022838107b600548ec804503fa1c7c32e865b009606e43bd404b802a46448ec804503fa1c7c05c865b05021974031804b02e5018e01a80150cba423c09980d100e1011600a865d211e196c01a83db008a0d7445e86a30f2a08e41238b6b03920082022c65d0782011412383db002a1c7c32e908f006a2fe4144881316d60a54167855710fe4f6a022c65d07820f6c00a803507062fe43db847b025900561ea83dd002a018c036806f008a01a2037c72106ba0f6c32d8035028a08149e4406d808a018c390865d002a00d45b5807b00d1011600a806307b61c841ae865d0cb600d48e785ad0b7a01b40378135016e02340fe80450ef614f402884e509c6142424f851d0b4e025c677813f157624b44a58d7e812f33bc2d38409013901be390835d0cb622f414b8779017901b632d80630cba473c2de835d002a1fa41f98297016e22f2031c015000a19741e04015802a018c03780698b7e473a00ac03500c601bc390865d06ba2dac00a81450292161a00ac06f0cba00d40318b6b07b62fe423e80150e420d7432d88bd038a03b448182230472091c14a84350b5a1c2426c82210c2e0a8414b8cd9032e0e8c9be80ab00da01a4517844512ea07fc48a8b91065e40ca036c06d0c6e21f4438887519b2025c05f81c304c22bfc58d83ab1609025e66c91a280db07fc0e34063802a00d403783db17f21c8432e835d0cb6473c23e806d0b5a16f419c809708ea061413980630536185c08a89c514523364584889f145e45a428484e524ba184a08ac115026a073490886130a12058c0d08d8319960fac0bc41cd826a0e941f191d30c2614240b18179034311042b6884510f6026431941798e16360c5d78d6b1aca1a4c9e9416399b204fe345870b1c062aec457832f22da14da08accd9026a29dc09f921111aa073430980e30a121b1c0b0811518dd0586663820a827f33641d291d30c26142404e81158e1a0264701883b065e2eca04ecc6f192d025e00a806f07b600d432e865b239e16f419c8cd900da506c2d6872117f211f41ae88bd0446091c14b82a3052a0e9c29183a3053e058430b937d03f602ac04b8069067e25d40348d37172234cc5128162812f2e2404b81a10c6a21f4423809d15f23634582409d8bc2468a04bcb1115e62c2c54e8b0f0e1a2a5a01bc68f17bd00568c882c30b7e0b0c037865d06ba00d45b5868100de197401a82c316d646442af85ad0cb60044590835d0cee0f6c5fc87210cc209fc1b888bd038a240c111824705420a5c15182951f3e10d438483a7074604541108617053e22ec3b586970d7619c407380e9027e07fc00a8037260a195200ac0150c6e21dc44f887d10461ec438584c302f2302404b85090026127424b8b4b15aa106c27884a705aa20b43be88ad013a1a4c9b2409789c2025c16acc09038625d41f281a108ee17b20e1c1c312e9) (q (ReplayFast.packedGroup 6 0x14602880c0828f1c8438187070a4504e69ff92f480a31974002805106ea0c2a028c62d0cba00ec344870b00a204e45168a27144628c438a85e30d362a9a09cc62d0cba1a243858139028e249421a8e530b5a056410e872f045e10449d3421d94b20d14541415988ea29c20a3c8750836220454188bf14b904e653f8a7b14d6295c2f185170e2a4512028c62d0d121c2c5178a8514b60d2c537403b827200ec8ec908f0c5a00448c885ad0e4219740a380050e1618b40ac821d0d160a242208a4500a2290a144c925112a21f439886f1108e290c5838a5e843b29bc5268b9914ca1d5495c809910920f5c1ef87b3143620047aa899c82b329f45248a630d1636120a3d1d9211e18b400891910b5a1c8414484590a6219640af86691c3a0b9a044c721051205f435487c71c120562028c73108c500ee39082710c5a04e400891910b5a197401d855f0b7e01440448147043a0ad6220892510fa211c95c82c314a10876220892510ee227c02880d301a202bc34b885900f2142419383550859051e3458441000a27b452b853f0eaa1014531889f015e1a5c42c86d11476142410e4089888229f41618a5a80771c84138862d0272004400280890d1600ec21d8051149229044f186190e320ad40a38a42856b02bc34b8921146601a410ec4b5014500ee09c91910b7e1a2c590872104e218b4008865d000a1c2c14a839113d2294c38c803b14be051e2a38731043900ee316801114a611a438c91910b7e16b4390850f007610d40a3403b8a9a18643168925068e21d42848659110200ec25a88bb0ca611cc9ff94c505690e46345862d00221c84385851708c60e4421a93f10bb6051e0a388f087232a6c03c41479bb6051c0a180f108390a568c885ad0e4229ac28b84630e66285c1ec83d70f2e11b44e940898c5a04e4008865d000a1c2c5268a7d13e2296c21d861914de0a5421a843f147a02241c8809907ae018450d8a6506a20682044c7310e66299450d854d11760d941fa808887231c6410e853d0a8e0e4214ac65d027210ec537862d002229f452d84690e32186400289f1164246443858295013219a41eb83df143607fc32a8351208606842b783918fbe299214ac6190e1652c4791873310ea286c440841505290db620d89248273197409c908f000a1c2c8ec804507220db434582a308871cb41cc43738e5a2252151ca3113e629c422082a286db0e4430c862d145e2a144f88a6f17321cb4389836d0b6a19a41b9828914c90dce2a08372872329145108a4d072e293a022ca7f14d628ac53e872d0d16011452441398e42197400284430e5616b409c436386c6249209cc391088a11ac23b8139079a277a23bc68b1446106c220892482731cb4345853f02721a2c1e6841b13163e5c1ef84a288d728c406e8a5c888b18642af862d145e2e6454289f114b61cb4389853f1576151404c835107ae286a1c8ca7f145629f41bec72d07cd0dce2a292b906e6211443d863686eb18b4222846b0e5a0df41c88a2708820dd21bec55f145e2e64537837d14b511ae538839115091116535839114f9110e390865d08861cac2de8a211492290452683cd149d110e32e830b08d6030632e80c11b6211142218a7114de11d61e68a528887186432e80050e1611d4221839713e2296c39084690b6606841a683730306156414b908c88871c2c532844314a111d63858a6714ba2a143988474818329fc53580c10e5a28ac3858a5714fa11d62d9868b0a2e49b2185ca21149229145208a4d0616293a235c65d04c211d423584459446289c5188445145d11ae23583b70f4210fc396887d104629c48b08a5c88eb1c2c53f8a6b14761cb434888a9106628ac3488511087e0acc266446b947a28d41e68a3e88c31c6487b8ea91531111e98e8446889750ec45f444787424ffc2e844458e16110e34583228847110416143ab887e12a43d04391875611041c8441b90ea21dc8b6889f062d10361a884da86c70d8c43e440590ee210431d83770ad10ff629f85b116050fc6709859c872f145c1cb43e78d162aea1f2c72d0f3d0ef63998462858711a438c891f108a221c16187468757236431680110d161c2c1d588a9115e0ef43b2916d062e346a1e6c68b03de0f06443888511a6228418b42e990d6233c1bc4061a19e12d48db80a705d245bc03043bd91b218b4008868b0e1614fc38c8323043a301a1d5cd15075634fa18dc31b12890cde2f18336875716bc1a2421d8c3208721cfc05300250e66389869f11520ef44b943978d161c2c1cac72d0d3e41ea1bac92510ee227c43a916d0d160dd418b8d9286eb249443e884710ea220430c870b0a7e16c438c81ef0ebe15a41ba8c3287231a2c38580db112a22cc406884710f20e4437a932687232c1c2b285af1a290df62da871308d2178c8e243798bc61d743a1436d8e1652c439688d9054631121b1c8470ad10d8623c84fb09c50c5e34f8316869716cc1a243478b3e24921a2c7150bc61cb45f293e6867f158437786f1154218e219cc70b0c6618dc39a83730f69036e37786f111b2036c58342a38b6a0ce479186f1054621f219cc70b114a0ddc2b043238e5a1a7c268431b975a22fa18bc99526d50c2e28b85e30b110bd6841908709161ffa14ac72505290b9e38594b1157635ec2318d6e840b18b4403844304090b7e00283e085bb) (ReplayFast.packedGroup 6 0x3060608721007604641ae822b0e5616b40b981d30b7e289c52289cf14d611043498ec910fa211c95c8a5f21fa04fc1ee83d50bed074e01d862d23b2082c4e78a6b14e21a4c1064173818204640e9817311b227146588a2a82e71c8439585ad0c5a0874342869302e627244e989d50882186431b887d108e2c1c95c853d0fbe273210ec5bf0b5a0f741ea821d0d46176c55d8288843b087422083e5051332bc52441d38182046411581d30e421cac01d862d07ba476410585ad05121a4c4ec898313a6272c38981f10bc60f546ee83eb1385082e1ae86b90416056c3c9834085133d2c467886b0b5a0a6c194828928aa0b5ca2b428986ba3d2c42688050b5a104c1f183a50512055c09c86e90dea18646d8858f14ad0a6e4ec837913950a261ae83a502720f5466c8974843b1c2c19f83e52341074e01d82a300760f540e9420b845a22f20e9c9b70416269a08cc0c10e4200ec39585ad0232074c15a86930e160ec44ef821d13c5074e151829a82331c84395803b0c5a094c8ec8119056a1a4c144801116420ec419489e513da074c38c861908d221d4836888125a23a3432942b5876226fa144c5ad007608a438583b113ca2d740e989f310ea1cb48b686e704d20b140624119a3b200ec316828900220a8c01d89af136e1c6454d8118851300ec114828905471a4c4d04289a3b21c8439585ad00760a2214dc229053626b42da89a885371c2c4d6821d13510a5e4d785b313510a263858281935e0d144de4229a95626ca062c3b113090306390803b0c5a088c115872b0b5a03041ae83d5117a0f74140822d0b722d4c0fe82290d7209dc1d183a7018a1dac358862a845308a40fe92570d2618c44d0828d05060a4474192d91d3108a609a870b051223644e2873704521ecca638b4f151a2cec0d683eb05b6131a144c289045227240f389d8851326b44d38441285108b61ae87210e5616fc0a2c22d028a0ae48eb93c8818300ec060427183fa08b611693c727064f22116c3a507460dfc46a422b807618b432f421d88820cfa102c9b3135e26dc4d483ab13550616390802b04ee150a0afc7210eb20e8209bd075052639fa08bce5d05264072028c72100a209dc09b80ae80a300ac1b38050819b033408b4159a0360a2c72e411796a2230473640db92ee4222066c28d05060a4474040c1859e0302062c595260d03064d0822b137d01c6062850680771c8432e803b01b2035c06a808f0052009400c8027000a0304847872b241616f406686c300e20f5c0c292ed015d01c6316803b0182001432e80270052009400c920b0e421cac2de80cd00e2032c8c9908f12be096415380db1e92045c2ae94a881b700ec00c80c10cba00140138029004a482c390872b0b7a03348478158819b18b400c802908be00940a880cb01ae464c0498027127228dc10e88f711fa0f7c47388eb02be096411682f4818300ec06d865d01b2035c361876b0cba00ec01280050032032c06683df029618b406c8095011e00a4013920b0a72030422f88fd09be2e2c47c40cd81b600ec06a87210cba036406b8029004a00640138091000a081405b81512416033406042058076035c32e80d901b61b0c3b5865d0076244401d8025000a00640a580d70cba036406d86c30c5a009c12c895f0196025404780290126482c29c80c108be23f426f8b8b0fee24ca060c03b1e7a171c06040db8076025432e80d901ae0094049800501b60f5c1ef867d0cfe1b1c382820504420d02102c297053609ca06dc03b0cba257c06a80cb04061c8406c80d7012a023c014801901220014316820505be02dc39583a9040e138c42891930a72036c15f8010840b036406b809501260fdc102421d819600648c980d7004a024c49c8a3702c223da102c6c70cf908060ba943483630da4a0941619726254a06fc4b50fbe174c37f87030e0e4ffc47d83a481b71b1c37d84b9005e189c60240afa3d22d8a046c5bd239d01469ac83a4808b08b408c403b8cba1c8401d8051211e01148c891d90b5a18b4008870b0d120234057844115762b2c06d8a6c815f2914525872f08c50116028908f0cba00ec002870b0c5a1a248ec8045011a02bc46c8399146102f644f88cf062d02be05782a308820dca057ca4f072e2912046ca2f149a2b2c540405d87ce110406d405180760144100843b0c5a00448c885ad018e1c8432e80050d12087414480af00ba0232057ca4914f6037c52b408d8c321c2c15a89e31482292c506820514850176002865d018e18b4008843b05121c84138870b015e4fbc0b083f30d2e50948b983e303d207e4006856b26b202345b085d30b9e06bc0d8853d0e0e13bc05e8185053a01744e589d5137e270c21a871908190a26385862d13e2296c5268a8114fa286c5cc87190a7e1032100c0510076031c390865d000a0802102c54706a21a6438c8ad0840346442df862d002216b43858689040a08741448a5b14de08042ec82ab14c90a262318a53089629b210ec7330e5e2862100c62d0d121c2c4f88a6f101e1b9c10083df133908165358a7d106e118a028c03b0e421974028872b0b7a0566385862d0d120a243968159112222bc10e889f119e222430d87d10d361b4418b866b086a100c102428994ba28c45428a4f01ba29fa117c3eb07e1087652c8a7b079a28b20acca2f14b62934540846114f9))))) (q (q (q (ReplayFast.packedGroup 6 0x28543998204843b00ec04c8a77017b1cb4448821d017a30d2155c65d052e00ec04a87210e5629dc52a910b029e02642d682ab086229e45908a470a7e1024159c03b0e6637a423493f119c10aae39688a9115e20ec3b2916d062e35c214bc08d01110a56310896a850b41fc26e4281886a100a12bc7131bb909462a6835304a108ee12e80b48473145c1ca42278566225a107c1c30f3608eca4e42058e1a2a6c01b41a38d1e411460141498bc604a63028e792741027634f91b481131c840b4809d011208a435781390d1e0aec09491d9032e4fc414241298112027401d85f9057604e4114919102d21c842df8129018e1abc8c885ad0556145c34787a919aa118c12b870f0bb22792094d1910c4208e41024089813a05a4390803b0cb602645348a77002204a48ec809508c61cc40a48a610fb202242a4414983fe24540a7910b1bcd04a604e803b0cb605a404c812907b229dc53480110a2e27ac4e88a15065e1c3c50e41299642464401d865b14aa05a453b8a69002216b40ff891503464e9c6fb846905290276113809d23b208a40cb82bb027205a4357822b0a2e1a3c3968b6f072a26da04ec227027205a435782290252065c04e4143857226b204ec18d05761a3c115872d16de0a02019c62104721c849e4811920421e9404e825b00662dea094c1690252089c01d85f9041e050c0a442578d1e0cbc56641498e4205a41138129007617e40a48205007617e412b870706ce15dc300883084af08a40c686af0576145c01d85f904560464324879b0f5214c42ee9158829314b40a442058e420314322811923b61c1c10241438452063435782bb0a2e04e4347822b0e5a14cc0a18e690a62147c3d485dd1c4e49b2107c7210c42083c062872a841f188411c872104b6476c10781470bc9083e10787a484731c8401587a50a85089e32d803b02d229dc53c809913d60876387844314e505d65148a5514e60c6c53a41698076197432b85f8825304a40b4865b045104a60ba822b05461abc39681390d1e04a48ec819705761e24105c2bb0fce16d43e441978e1a0ae436a4139856a2682094c175054607c40ba86af02520d0c0a781ff05fe16fc7b38dff2062535c195828082531c840cb81390a9a04a409f8774832f063415181ff03e2065a094c72102721534094420591fe0aa20cbc22b0e5a1ea42ee8e012125063610e829682eb196c0b4c03b14d200ec04c891503fe05d40b491d9012a053c8858de7031a29e40cb8a49088635d20b4c365007624540ff87210306068c1028721007605a2102c72d1bee236453f84691b35068e3878df5186a307c2348bfe82eb00ec04c891502ea476404a8239031a291c0cbc5b51451063653b93a7145105d604c87210076245411c81750e1e05a69b7816882eb30ec5ff8c39186a2fcc28b83eb083105a68498819274e10c469983231a25057e156828d05261ffa0acc15905060a4472f4137826e0a441468ea282372d245c48a9281fb1c842cd83a481ef113422a82a8818b1c84060c4570ade113c25540b78d3e374204ac70d0e1e3052049c54b02363db203dc3eb0bba06340ba86ec807703040128019004e00ec316807b012649cc16a4093a3b2009c1ae80d7004a1c8413b93c880f70304065803b0032480406c80d701aa023c0148025004e0244390862d04ae03dc03d908f02d21cac2de848108be054407e827702be03340cb81c10fd501ee07b862d0076030412b80cb0032480406a808f004a024403d8151040602dc06281a3052238aa03dd1d90076030479e87a901ee18b412b80cb0032480406c80d701aa009c390910700f609dc09f815f09de03343ba86db25d901ee12b80d701960254047809300f61abc1a482b5044e3e941958f150b8a41d207bc0c100762392060c721007618b4060908f0e5616f40e980f701821c8439585bd0b5a423c15c80fd08820ec44f2820b13d903de06087210e5616f42d6908f007618b40e980f707be0a8c4d689a9136e26bc16184410c3214fc38c8845108e21ec19c89a281ef00ec39080c1211e1cac2de85ad070a26b44d489b7088218644d086931e4621d443e884b1102208c4d7853f08d21c648ae8e5709321644329839b01ee075410242c3888250c49b88b2a83a70f6c0e942b98762278a151c0c513010a6e345844284174dc42348719041509a69db9370840b0c1c8fb40c1840a0304390872b026216fa102c20507b60302102c0c10e4200ec31682690022476411483d705361ae45908205076227941ef81ff045218b400889ed117211a41d589e10d8a39941488293203e0bac816420593460f7ca6391d903fe08a44d78b210c5a0044166870b136e269c102861908d20eac1a886c5034239944d881210a9a143ca0f8f0f014e039a14dc70b0c5a1acc3578285850a0ec4144c3bd13b90a162318733134d09a606083d7050a00ec11582290e421cac2d691d907622794134854d02720f7c094c13f02520384350815e84d3277c4f689dd13ce09a493391d0850b0f5c01d822b0452268c01d91d90e420a1439585ad135e178c144813907be04fca6381291bba03841f1815e85131cb438589b7134e26c4174861906a22262142c7130e2a2d6a115c9bd076227ca10ec3b10c050836385833e84170a1442241d386ba0f74138838302e7056c08cd3c923ba1e4c1d280e102d1) (ReplayFast.packedGroup 6 0x11f4069883c80e301c423e407b9f5e1d1a029c5010ed5014628086c6807700ac00d8258802f1c2c16e400f80760d74002800f002e52ec06c80d701aa032c0129105249e042432b819e8077003c0b480172976036406b80d501961b0c01d81f306921abc028908f0452080c29c82bb0a2e014c34c890c80a7443c208905a80a3003c0b4803b0196036406a80d7220a005ca5d86c3220e02bc0a380510eea4bb201dc65b002f003c01d8908801f003c02980170112195c03d40898112001402b808c80f7003c1ee83d5002e014c1ed800506860224393835d211e476439581ff24ae2d4c03d80b1074e03340a6859b0b3217dca6380590c42085c2988241135101ee00780170e4e014c04483dd23b22d4c0fe800524ae1cac84783d507b60d0c1ae9021027209dc9b193c712ae034407280fd140a33bc21c853908f618f42fb8afd0cde01ec0af89c513ee28bc5748a2080f707fca63824100f5023611f81b3053102261ae8005070608fc12781b306b1014e00b8727001e0014029872b24ae02241ed80170e4e003c1ae83a70b2a02c4002808d04aa0cb2046c017001e00ec002908f07ba24540ff81591369022600780170e4e014c8ec835d03da0f6c00780051b6a00ec00780051452495c00b908f07ba2d4c48a81ff03fa04e413b9363278e0394186847b198629e44da8117026e0a34148873d1d2d014e00b8727001e0d74002803b07ba0f541c183db01260954847872b03fe46bc9bf8089074e0a7c2ca85990352014c08d8bb7132d022601d800f000a0d745148383235e0f7400b908f03fe1c9c39583d524ea47740298a05053e16645c48996802f003c1ee80b5001e02240028721002e0d74138407b80f62d1a044c721016a003c1ae8005070618fc08c852323ba022200bc005011a08b4390835d070608fc12780170c821caa05ac061001d029e002865e80c30d74002872103a605141ae800507060f6c0b940518dfa04fa007c051026201441ef800f0182195c046805100c2031c0f986af0576050c23480c50ede02d40ba8139015e0fec05d876f00d2139426e80a716c2039a05ac06103e6031c2348719001e02340a186570d5e1c8439585ad086a18f448f87ab108a144c443876b284a08ec34b818501ee02d412e93c8818b0184063800f011a050c29f81f3057611a438c82a3032e030432b86af029e1c8439585ad00a208ac396869f018a10d421e817504760f5c0998223049a18fc0ab817907c64f1c4b985230d060d3415480df0a3627ba0bcc3d7074a0e841b48a9f04ee0bc40cc81f506c239620abc0c702ae4ffc39f85eb19ba1ea2099c64504b6185c382813f09ce1afc233813327fe437c8098f9b077605e2062c69f0a7e11a438c891f238a1eac422883f0be21464410888722da212c24c80b526d64e442c8400f8182195c02881310e421cac02880c1001e05d431281ab018a2dea0d5c0510182003ca5c85be833f1d5c3b5418d920a3964241819f1fee067c7808f5282734f1c9b191ca80f72a3459d8b41169e01ec5a240df912612cc59e40a9836206aa007c06103e61abc00780df0452082c15d85170b7e031c8c881490455003e03081f30d5e0aec11485170e420304028813923b2031c0c6814904564644054857b001e19920d9c7030c461c9c15487a3006106c64b3848b092244f20bac625047a191209cc70326da06da06fc13100a10306161806180a204c403040bd846e0bca058c7270361018632e806081531c9431e80c081431c4c17140618cb60182044c7cf0e110186030803b14ee29540468a47012a29cc0448a3901422abc21840a1807629dc51c868d0179022602883df0076018452a808d148e29cc390872b0b5a29dc0a7910b011229e4218876f164201a423482b31f3220ec367861301423e02044c03b0e421cac2d68a55011a291c29f910b0ace20fc8b68a73012a29dc05e93a10bd6298406f868880c301441ef865b00c207fc01d8a6914ee295448a808901521ce4298843114e62c8405884692099018632d8051007629a452a8915011202a4534891514ee004428b860b10da207c52a81ff232216fc1ce847d14e611a48ae8435027201840ba413994aa29842ec904e815300ec52a8a7914d2178c53b860710d245b45e58a72811316cc5144051811202a4162821d211e10ec32b80c702861abc15d81f308d2014405dcab704750146054808900a201a405d8613284a06cc63181ea817708740548089058a04e432b86af0876050c3d48731040902a6044908f00a20b1410e8089045604e432b83430d5e0aec0f9868f0176031c2f587a903ee142428980a9047726ac1d889e083ef1a7c38983030da20f8c4508447110a08ea063c9af07622792054c0a90c2502ee34f82c9274102a639080a901060a1432b86af03e61a7c34782bb03ee0cbc36982ad113a03dc31e916d0e1223249b583e301750146044908f043a0224162805108760f841b28033018d0146162821d011208ac09c908f011a195c396819702861abc3478f0d100a01440f9906f072907ce4db83b113d901460f481f503e60142162c21d058700ec2fc42b98b6e04f416c421d8cb6087215ac73305690aae23c847d0856173a14bd26727410a1623c948905090876044908f05560a5c10e42b5974200da10ec03b012a197453b8a47043a29e41ec803b13a2)) (q (ReplayFast.packedGroup 6 0x144c4f0404d93da01344f0814113e2277c289868d292e0e544f9404d93e605044f8808b13be01344f589e321220df2026c08b13c6277c84889e50a7e525c4f6804d13ca05044f889f313ce4c6414b91d0809b277c4f28141013a1884026409d93da27cc0a089f10e2a1cb44f781b1117e187444188ab001e0e1c4ed404d82d20132045c9e3013a27ac4ef808b028227c44f9894f1ac21a5c34d85dd13de22c44f3409d8262525c4f9814113e21cb44df89ed0cb61a7c0d189a2806316f405189ed13ca1c5447580eb038652743cd85510a9a00c498c89bf0d1e0272075c9e50e2a1b2c4f0868d013a4c641c9854d27ad028e475871f0a961f3416c855513c2113c31e83310d1a27b44ee841907de0ae44ed408ba11e27a2038c0710d16028c2d685bd13be022c4f181e713e5028e0758173014645b419789bf07ae277404589f3235a27b2075c72d0e6227cc4f3871d11c5028e345870b1c061424307408b93da23ac0c389e501d6277a038c71d0e5627a438e868b0d961c2c2d680a3033a022c03885b913c219644ef89e50512040c9a585d9268e279a081c43f0d1621ac436886f10ee20bc40f87650c76134c24e8b250949022e051868b07b2022a051c71d0d161c2c4ef89e9117216b428b828908da0f5c4df40718d1627b44f4870b014627741ec8985117207fc8c885ad0b72277c03889e50f1211a46fb40a3820627b44f4800f13b61c741ab872b0c321c2c2dc89df13ca0684051410393de27b434c817a81d703ac21d89e2814709844f3402380460f5c1ea865d0cae094a011c65707aa06cc08f8023036e028c0c785d28147174c1e483d70366197405185270f76174c1ec86d90dbe0f1c18f800f04f24ce400e854d0026143427140a38cba040c05193f12655028e1eb81b307b2028c3d7410387ae06cc08f83d90205028e2e792550145047e25a8ef704da057433e8157031e1ad408f8527120106de00c8f3d0d6d040e27087af02064b020d9c1b3096a0f5401141b38796174a0d8d36b287e22fa06eca5114c6290c53280dd14c106b60a3800513c906ae007811a8333003c4f68197875a280a0c2c00f08a5050e0a18a0682f705f4342861b0e5e1c2c4a5817b050241ea0bec9f10283003c4ed83af0cba268a045c08b13b903ae38e90910845022e3f389df0e66525c448880d1086227c075814113d2278c4f29371011503ae4f189e90e66525c4068843029e07fc45c8f3b274e14244f880eb0b7e27947d093710fa905063f3949713d2278c075c3b501d6088207acab102f903ae39989df1122227c55d808b93d60f7c4df8b250cae27c2040c00f18e900e60408039000603ac0a089a501162d92075c039000646441ea8081017603ac756926b16ca2692075c039000646441ea8081017642ac07590ef01ea3e8a075d19107aa020405d81350072000c190818503d24c8c0bb8b651f96402c54492050826469c402876d0f5a03ac0d64185810246441ea80bb00720dc400190ab207a061479580eb0eda1fbc0cb8b650765065e8c880bb00723cac14f9057255e37e41669285221106169378b0d20fa0b34189882a81eb03d417c932302ee3f2c97c900a81570f6c1a1408b9bf205aa040c039000602045b4929b1f450206040800301163a2c148838120c9022e141828b070239f202fcca9194a1a646534039a32200e2001d191000600e63f6811a80074cb40c2945f23224ca400183d501764e741ed89a080074ca4996818528be000c86890ef20fa4e7404582f7032e0bcc1eb8df9289609e413d9137005600bc07080e502de120489183df09f249dc0c98ead201600e407a843700bd000e0c29191017609e4994932d030a517c1ec83d7032e007478b80030155065e58e83ad163d0616996818505260a449949072830b061413c827b003a034490041859d420a349948e7c823736b408d4181801e31cc1d683af182600145aa41798e7607aa0bac3d5029d012602c804927a1049e0a7814b024e15da039c59700e505ce385868b115d05a625a8e3b060a174c280847082bf0eb459441598b62395a0abc191096d051e00789fb075e26ba0a2c4d522f60604298934308b251948bf8e0a80cf019c44d4143875a27c2099c57527a10256385809481430074a424047945e050c0508046823b1a7c38b916d11024dac1c5853a81431c3c00783ad07622ccc32d801118be318414d8c66808f003c46c893d127e2f841d78b27028a0fb438b814717fe04cc3458c010d3e4a0c30c923d0832106c79183f111a2234c46b80a1008e22143b28389071e0824131823125221b4c42987bf082e13ac2088335102221cc3a8846f0be204740ec4147801e2f841d7865b164d051632d828e8287003c002814300822cca0a1c005075e26a209fc54b0b721c7c5548579089e16942d04137801e1002099c70b0e1e2ffa08dc9db075e268a08cc1bb07c1045e7188f1b09163c7a084c00f17c100c6126823d006103f60428083019e006e00d816681db42941458ea4809b013407640f98a7e16c407c40f781a2033c1ff40df879e0dba06bc3c30425035688885851f8616047df40cb83be1aa2060c0e101810316199832913ad019e3e280668183033c1a440bb96622ce205ac6dd0ed502c690793b2815f0c3c8e540938992512c8e5408d952a2a2c5488a87151e3eec544408988fe) (q (ReplayFast.packedGroup 6 0x18c4d6844100ba1cb402a82fd135e1a4c06f4055809626d402a83ed1366531c13a405d80c626b402589b5137601d44d989a90b6a01744d44075809626d44dd868b00c626b43858075137a1cb4459884713524dc484789ae80eb018c4dd804b136a1a2c4d689a9009626d400689b10e62110417e89b680c7003c031804b0cbd018e4d289a9009626d48ec89af136e11a403189bd07da01544d994c70bc616cc12b40638e3a10ec0498aad00f607fca638fa9071e4092025c04b00c626f400689b10e62195c4dd843b135a02fc1ed82051341018e03189af0e2a195c4dd89b70d3e02fc32b89bb07b60f544d0822f134d018e025865713762394031854b0b6e01d489582d90aaa26a44d589bd089e144c346871f0c7a26dc1988419134e0fbc15c89a480c726b43868657137603a402580630a122092031c04b136e195c4dd8395137a00343e589b10d2e1cc483d404b936602744d6870d00c616b40618729135226dc28b80c913561a3421e8395013e012c4de40c980c602742df80c3136626a439489ad0e1a0324074c68f01bf04c44d040c98a2e26dc3658395137a118c37c87311361018e061809d135a1c3406489af00c60f7c4d089b701be26f438e83d9056a269a06fc9b3013a26b42d780eb1351018e06f86cb1366018c04e89ad019226bc2d789b7029226f459089a90a6211a48a640df819226bc4db89a9013a26b44d9831b1372188428b85af24c203ac2ec89bd0d5223ec4d840c9819226cc4d4809d135a16d44d485170e3e26dc09485dd1362154c07a409d936626a4074809d137a03bc4d785b90f9a195c4d585310cb226ec3468e2501bd03be061809d137a03a44d489b3136e03ae28b8148813b239407589af013a030a075c5b901d5027607783df07ba1c744d489b30a2e01c4387809d046a26c4128857f0d9626dc03d8469063626e4130825b135614c421a8e1f044d03be38e80e9135226cc4c091910b7226bc061809d298e07fc4db807b08d237d46fb8788813b239434686830d1e26ac4dc89a10c420272074c5ad01d20322075caa9027a04fa074c9a9136616cc4d787cd1356195c4dd868d01d201c438780de81d326a44d985b3135e1f344d5865713761a3432c853107ba531c0ff8dfd01bf08e44db40c9a32226f202ac72d00aa26ac1db89a880ab015423489a880ab14a43968719158a1e3c4d485ad135a0ff455d844113721a4c8e289a10bd601544d840c38cae26ea05fc00f247d02a609780de814f00340c44041801e0102051c00f15ed027e38680be810f1a0c061406580b62dc2008c6570021016664883ed1b8100fe30c868b0d3e233c46888d310ee22143b289252522120c3684033a35e495c45e40239ef60e0a006cf49001a184c032871d0d525094011852f05c2078c01f4023801a184c03286a9033e021c011871d078e026a011c00d0c261aa4032819f010e3d240c388e90e3a17443838023000a0f540e78033014d008e006861300ca067c2e980591e925094354808701ce041408582af030e008c9f88071013e196c6d6409f893e07045908509028a00440e380a3171243244c640238ed600343098065033e174c3a985d10ab61c1c02c8f49284a1aa404380e7020a07040c3871d0086008c0e7408783c610a4a38406589fa140404f4059801a184ca498087015201941aa80c901d22d4c0a7814d00b201dc05340e9825a4bd2064c087019215340ba40c9815223d4043880b11d902a6006861301522c8c292819e81530034309871d0e8e1404077800d0e961cec3a381e303721b0a043c0870dfe06d42e840878e96021c0f1818b0137003c0e740878e960f64043800f01ed021e2e98747001a1cec3098501007e058c25a8efe807f019404d400d9e92003401f81af0ba2174c37f843302f100fe006803f0e3a23a40658175039d00fe405800d29261dbc095872527e2055430685fd25ea053c002827080474f24803838305e60f82006c00f001a019438e93850d52032c0e78023078e03ba006c6a9020603ac7a487390bf6077c00680d301d207e40878107020203dc40593f702ce1c7447481870ed62c840cf80111dde19841aa88f507ae116438482ad157202a432f83d504fe00fc1e886750ba500fe0ea85c1007e17342b1808701922e3c2768b931e663a5416894d68193158c2fa885f10c647fc3c282f72006045c8f68f78810f075427b858b0bea17cc43082f7245a3a5415b848b1d2100fe04380c90bea218442f8863248e209c3c282f905ee140c08b8e950d82099401f90db02763a4a006c1df1e921dac006831d0a0a0ffc9a881fa81d704341df80eb07ae3d02075c10d0e961d3437f83110b9e141407541038206174c2e781db0dfe1d2c1e381ce82071dac282942501d6033c38e81cf07aa196c08d40eb9e920ee40068b36814726645c48a2a813b19944b44071809a27ac018807102f9022e32e81aa809b196c0d54031809a47640188509009a05044f889df0a2e1e3c4f4403193e62794026814113e2022c4f5803113d202744f6408b8116268c026814113e227cc4f6840f06024c645ae843505a5022e4f6804d23b227cc4ef814113e2022c4f4851713ca027630181488117277c026814113e227cc2de808b13d627b404e86ff0e3e15dc46689e4813b4cdc026408b809a16f44ef814113e227cc4758031041e) (ReplayFast.packedGroup 6 0x140098c20802b000c5ad4013801e0eb46414003875e000c02386570006003c0098c6111b228a401a8b728027000c1d88108800701dc39c803d00260f540014013806e423c13f800f24ee0214978922724ae46bc9679461019e0f7404f818d130d000e1ed80390006033403b8371006e423c0d68739001e100413f93f508fe002c501846901b9000e03b8037211e00e413f80030b7a037c39c822301060f6c00980150556018a009c037007209fc00185bd00ee0dc484781ad01060f6c11180df0b5a1ce400784010e2a17ac075849f0026195ca47807301da03cc8e240eb86e200dc84781ad00ee17ac007877f10ae213c0ac8a0280e710f446d4063802601cc01b8657001e018c5058441087a14a46354073801e100436f8c428027003c039827f06860ccc0094039806e423c13f80030b7a1ca401c40e987ce280201cc00f265209e499c801d04320f741e187fd0705000e03b8739001e10041b88037211e06b439586ff000615dc446907f0016019a001c0370e561c041b8908f035a09fc00780df0b62000c01c8b690706020c1ed821b00fa1b7c1a140dd9d4e0a2c8534077801e01dc1d88070806f0ec4038800f006e01de0088a08806f0374396803704fe003c03b8657001e0f6c5008a03006a270206ec739007b0ec4018403781ba00dc1d8827f001e06ac5018011141200f48ec81ac806f09fc00780df0e1a06ac501801114121cb434f803707b6270206fc00f13f1037600789fe819717742f58c7e802b003c00a40458e320112062c1e30d5102be3c183c30595010e021876a8157003c636409f87060f740de4093802206aa046c717010d00d630c803480df12b4308406581a24a22019c2150e95008e3c781fe8023003c019838107b600140199257004600441a180748067008c008800500660e0c32f870507b601bc1a180de806700cc21d8011000a088c928804b00820f6c1a180c500ca004a041c3db00c901ee18880ae80ef26ec039c3af140d00ce00880050cbe0f74007800501260044019870500de027c1bd800501560332037c0050093489c92886448067001400780932322004438e83db068600cc2df807b00920e0c3e192570aea14c406680e913510126008871d0c8608fc127863f0e12153c2a891a500ee067a019c00500220f6c1a1800f012600cc1c1925700e900ce31f881507aa08ca011c00501250046024925100461424024806f00660f54065902b000a03f493b92f10022489c92b8083010a0f741c1801f019e034c07b83db0d8a1c1c0e481bd08f64fe40c689870b9e0ebc0464033800a00ca037c0050272018600e808280930f7432b800501ba0184049871d0cae01cc8c88005019601242b783db0096033402d81a88093008c284902b0cae01cc21a8049000a01bc0668b570fa22d6206ec71d0cae01cc8c880050b720372039c3d500461424008871d00e6003c0658787057d03a60ff82be80e701248c8871d000a01ec49385930b724ebc02583af13f101268c8871d000a01cc03d85d50b260124a1282b10196012c1bd80cc80e7157c32b871d000a01cc06ec0dd019601bc04980cd013d01be32b800500dd03761ae81ed1ef622f2065c6db0ed501ce00280230a12004400780930abe195c8c885ad0e3a01cc8478aad111e051c5018423140101ce00280230a1200440078093232207fc2df8241298e282c36d87ca80c7018c74c828b2131018e14385ca8047008c02ac6d90ed5008e00783d50045012638e807300f5008e002876b0db61aa401180110e3a03dc0e780cb009247640428b21057d012638e801100461dac36d800501261aa407b81cf019601249c29191010a16fc15f8073000a024c02a837b17690126002908f010a2c8450580548047195c38e86a907aa003c0e780cb03ca008c21d8b2308b1008e210865723221c7403192eb0b7e0124938802280df0f6c5af4063a3220014913800f0126195c38e83dd0ade0f6c0318bb500b601ba01ec5b301d5004e84780131262522417688c28027423c002872901ba004c01e906b20e2121c836924101bf0334025403d800a00f40079329213e0a2c02a403da11e003c0028371035a012c145803d04aa056c8bc816b118a0f548f080930016087c875858b21e100f6002823f04f2522446240138e5203742de908f0bf6001474f8e711d3218347308ea30396037c127863f07ba1f6c0098e3f1c6600f40d2843d131d037e007825502b645e40b58e4b028d0376847824901ba003c03d818308fe0d7c576800b1d2d0376248906b06f6060a022c69300890326385932481870324061807080431144010879b00ae0272064c00500aa003c1d789f48187003c35540bf80e2027e0028054813b049c2be403f813e027401f83d7026e0f5c020908f07c60f7c00685db0d1618b4387843b232216b406e873715761fec5068201131d00fe04f86a907ae003c1b88041001606646d4803f26d5027e04f908f1395027e020809d0c5a026404f89c904d2110479189d2813f010404e89d70c5a026438785bd239e274c4e0834f013e21d479184351c09027e38c8619110207bc4ec800d139a1cc482c409d86e2022a020c09d0082015204ec005030901d6066805480bb18f40924055817e012e1ee89b71352003c02e8063135a01544de804b136a11043e887e5137101564d2804b136a)))) (q (q (ReplayFast.packedGroup 6 0x24a200acbe717da0c045f44011802a003c06481810022035c2f1809708ca012c5f140d783021ce40f8870f075a025c06b8e9d1892000c59a865d18f61a3c1eb8b74802303dc00880c9030207c40078015000603cc0af8b3481e7060404b80f90086182c43787650e3a196c523868b01e503e601b80112072306a064c00101ee03e4064800300962ca207cc7c90193005400780050cb61974040c081075a306c60b8c1501364a0c30c8308810331ec63b8c7501361a2c30c83c12521005600180150102003c59a4081802a032432d8080802b03241d6804b002a196c59440c98192060407ac00f0096423c60840c983e2032402580f7006e03d402d40f78096003c60e40f58d161c748c880430b5a182c437876501e72e8436840c9809603bc396800f01e631ec0b980c90d1645b444f831718ed03ce39683ad183605cc08e8c1681df012c04540ad920a39640568e2a81db1c4c38a801281b7069c1bb80da81d7012c0d540e980860522073c3250051037e728838d1d4d037606e92e514e103762f580dc8107004c64885e3194901ae03580831d4e01dc8914083814e02b4756406ba2323a94041911280930014007801107aa10048d7925725e2489c07f83830d8a01ac38280490156000c0f085fe811b29e438d8a0114ee023453a40dd8bba294a06cd14f22b2020c76640d7812e177a062c07d0051005e00b935d075a20e2048c22b0bba08a203ac075012103060338a5a817f00cc2bc4029806600a2020c483008102d62448040815b121c02040a7890a010204dc4690081025e2d98040812716d402040918ba6025a047c5d7012d01f625a809680f7064404b40758316025a036c553012d01a618c840680b7003c0a14055806e067a029c3ad013d01160078b188087145c020403fa26e446483e90ef2156539c891403980822fd408a8c49253e17ba01bc65d012500d601b80388067153404b40298b9e025a00cd2f5012d005660a800516ad00361728776801316c4020400790020ddc75e40018126196c0038613001a025c8c880350b7a1c7400785bb0126005432e876b1f5e21943a5800700820004398801112461e1c0048019020e0f643d340198b5a223c07481428013459415380d72885001e003800f0011001e00391910b7a00441ec814e801301540068007232216ec2de8011277e46643b585010e3a1d2c000947700121c1400c81ed22f61fe40cf40198022053c280874b0032048c0e281bf01ee138c29a40198022029c60581c509c61312004c1250e12054400e836e800f015400c800723221dac28094250e3a1d2c3068001002200a40048bcf09ae0f6401980b900e100a600c9191000201042dd85bd001a025c39889cb1392275c07c89c6803300a4007871d0ed6001c00c86d900a500a600891910b7a525c38e876b0a02001c34b874b284a183428480410002003404b8731164600240478bcf09ae01a41ec8033005214845cc4033833e391c12d40298022464403885ad001a025c01a92b9108a21ec722801f875a2802004c1c100120244157401987b20fa2003d1910ed61404a12871d0e961834000801111ba001c2f481d100520aba003c76b0002001c0088001232216f43b5871d0c1a16ec7d780190356196c34b8041001a003c00a8071054e0e7c01d80331712260c4cc8997008a264200cc71d2322183446e874b0b7a0004006917b003e024c006917b00022f3c38e9191284a1d2c2de80110cb6116422f801902ca00a61fc83e0803f4b8c3b585010e3a00440178029005a007c212842728f200fc32d8459033e53240bf403f8eb64d8c03a4033801a1c74062927d014d00060009190804b01f40204001800249440008011004a00cc38e876b0db200fca3883d7013500fe01980010b7a183417883df0e3a00342dd80d700862c841eb87f1007d010e008845925d63dec1eb87f100d20dba01fc069102602fa019c5bb16421c7401983d7001e1e1a019c00105e2000400685bb0e3a16f406b8041002200cc01f81ab05420afa01fc45900b64bac056403380220004012c24503550006008806d00020cec0d54001a32201b401282ef0001009606c80e30086184c1ef84a0800316f403d8011000200cc0d580290b7a006422d85bb0902004401281510bd2010419e853502c20f7c47e40339eb21fc432d8348800316ec03d871d01ce00cc3b78613018a142405a853507be03041b082a50cb609fc16680bf086a00442de814f098601042d6800d012e00d401f8ffd000221140908ec4817f00442de814f00822e24057c6ad00e101b6006871d04e60374179818706b650942de806d123a0f5c057406d84e6037438e82f3030e02fc1ad85bd284a1dac3a5800d01be09ac036861307f202bc9da81950a6a005427192d3054e024a05fc093017e042c0838612806b16f401a40bf84e6061c8c885bd001a02fa06fc0e704be328206ed1910b7a09cc0c38093001a498c05fc71d001e0054153403f80e216f4885803f1001014e08280530a6902e64e8803f13ad02de55d80408157000c05d409f800602fa04bc04b015601c2025c0050006012a042c48f0081020e246804080ef124c0204073892a0102031c48b0081011e2208040807b327c34f8c9c806f00dc35286991ba500e66e4888b1b9500de05b8dce806b00440078c30802b025c05c4013802a) (q (ReplayFast.packedGroup 6 0x3a44ff4023a6ee07fc32d919104060beca2d8059004a031c007827d25d612b41538039062a037403a40218022183a00ec0110f1e003c00e919120ce11fc2568020803b0f6401180118cb619748c8804b021e1cac37f87010dfa009c00885770af205142248305023206ec0fa87a7014224da008c10f006a0f643d3810f0cba4ecc8e7803523220f640fa83b90e561c0403785090cb6012c00e83d30fa600fc0088b6500b601e45014011a2c60fb4008800913f500fe8c8871a803b00d41ec865d021e4ecc8e7806f08fe019c8c88035007e009c39587010cb6012c0fa918b07720f4c3e9801d25c63da4a2182a6803b004c32e919100d6479c00e403f80a20f640fa4039a322100401040358cba4ecc8e79191080201bc23f8020804f19749d9810f239e01bc23f83df07ae1e9c010d191009601c4005806718e1007601f9163003a449c053911c803b012c34f805a800b32241d68c26800700847b4865b012200847b48005003a196c900840101e6000c03980b501563a9a001c401000602ec756806322450086002801d004a480490d865b053a00840e68401004e37e401c4021804a03cc14e865d054a012435f8021006a243c8a3913b216a192c65183ad187d00d635f80b521ea44fc366892d0012024c07d908f00be00be1d68c2480431afc0208085006a454a002c021000a19740304027804e448c89780412231009e0139121014e445a013c085016a444a010c005021603cc02c86150092005e02d80710086028a002c021000a005c160801d004e00ac07880d1232225aa010c005002e0b0400e8027005603c403e80d3005e11ec02c86570cfe030436c802509e6044a00bc08b00fa00bc06780d1004e007400b80370cae2f14370852708ba381200bc01d002e00141eb808b00fa01643088020802f015406980d10d86472c002802f003a0f5c04591d907aa11ec02c802b239e169c1ec814b013a02fc21a934312f2037405e80170119015606991cf00aa4212010c3d507b2008429880b2811700141ea808b014903060158027003a03c412340a5814a473c8c89084814b46440528005005e0f5c06880c10b4e3da4069847b00d60f541ec91cf0e36005c02380fe81830074013802b01e2099a052c0050cb602461ea81aa80fb0014069802f08f60444012807d1ed2196c32b83d7068501f600283d9000a0f54015801d0e561bfc4634005801e034c017847b00b20074075865b0cba001422e80250c2214c2002c0cf00b203ac32d865d00fa4764015816f000a03441ff80d3005e11ec4bc8091014202fc354800b01ba019c05e80e714a9024606780910e3a073a048c0cf01d6196c32e807d23b200ac0b7800501a20ffc069802f08f6029404880f300b601c40058043023d0246075865d0cb6051404840a5814a138c27084350a12033c8ec816f01a20ffc01483df058e169c06680c100ce01c4046897d13950336398885d05fa17ba048c0eb0cb6197403e80cf01a20ffc069802f08f601ac2bb86ff039e002a03ec0d3005e11ec0158f69004a01f408b810880fb034c017847b004a041406780d107fe01ac0028059005600740c98153015a46441214059805e034c02c8df909010166048810f020e009403e8f690cae190c02c800f0096041c087810d01a209ec06680f31376010c1144091819e07e43b8407d821e041c012807d0c861e6c3c78657021e041c012919100b2034c06880c7012202fc00c802902ee2b0c1608294818f036405ec0bd1d8602d476740bd80e6018c8a840918096024203ec10f020e00948c880590202043406980d1005e00ac00e865f08ba2d9c37086c90cea01f46f780cf23b2012c068921103761caca3d87010e42101c1e980030176019c0634059819e016438e8001001e07fc1ec81ce80b3043c083802f01a6046c8ec8481004a007432d845d021a04040158027239e047405e878f000a4764083810f0cb619748e79085019e0f145fd8025086a0404068872b01e61bf433d8bf109c2127c02c8043049603f41d6807080b301c4022870f0e5a047c02c88af22da2224a088dc32506324a08fc067075a31fa08ec107021a1f4c108411b821e041c069802f0cb63da423d8024822f196c7b4802f003a0004395871f0e42046c1ec8401007201ac08b861503f2464a08bc01d0e561c8400083d90802196c7b4802f02361c7c01c806b023a00ac32e811703a10476069919282374c2c3074117821214ac017930b07b21c7c32d91cf00023da400e84010072464c0354109805e4c2c32d81091ed245bc29c80d10216473c1ec83ff00d61cac38e871f0071042627f85010ed6038c06980e5003a3da48e781672326101c2d1806b07b200e2081c5390fc6179a008c011157903fe008898e802b0fb400a40fd99460bf464e40838026324404180970c1103e61bb820c81e7012c0d5865d009601c4007805b009a007c1d68a0300f247644fd809b01f24644064888d01e6282207cc04b001e01c41d68a0300b6013400f807923b227ec04d868b0e1e16b42de80a3066e28245908e1f0ded01e600789f9008e0c0403c8a9b141103ce8a68fd90b061622026c04b0099007e007801e81cf296c009858914b9017e02f897b1909013e02784e4806b00d4023892c80bb04cc103872900b9035e07180d301ca039a022c04b008a01c2064d1d920fe) (ReplayFast.packedGroup 5 0x52d4003801e8027012c0d5865b0cba0072004c0030b7a423c000804b01d60024009907f0cb601747b4845907be510c010860d01e6412c01380150049009e576821505790096000804b006200940318e7306ee3902012cf8706ee41e2010c0eb000616f4009865b07be012c32e8729086a000401880b907b2002c061946308be50740b894350fea1fec43c88d71c8a29dc5008a7912da29ca00ec0030b7a423c00085ad00960072009c0eb000616f484780010b5a012c32d865d002604d400ec05b003a00c4010801f0a7e011c1b181968027000c847804b0e52004c23e83d905c9004e075865d0cb6000c2de908f000216b4025805b003a00c4010801f008e1a2c07c81a6801303ac32d8009002500561ec800a8013000c93185bd25c60022009c003009603ac32d80010062007c2de865d211e0074010804724a2022413780da8013013c22c400381d6003c6fc80130012196c8c8804b000601c40518053002a28242f189fa8007000c308402380e2005600f80530d162824a488a0280271974008c04b00b5002632e850900061854002c04b002d000e0078003241e012c8c8865d0cb60014847801d001200840018aed01c60394250816d00b601c408b801f04fa1a2c0238b6514120db450140058006196c32e9191009647640648011001e2bb40138015266e1bfc2bb84350026001408a8066802b483c001401380060f642504011a3b2196c32e9191009600940088509010a003c002860f0045004601280c923b2000c072865b0cba464402580f300220e145768027116e0a7413e80df00ee00140338023071a14949a18fd08023000c07985010cba03248ec91910096003c5768027002a019c893801300221a7c6444015801e009c00180f301ae197406491d9232200546438ca90bd6102c1f580d518aa0f5c3f04015801e000c07980d70e62140432e80c923b2196c8c8802f002a320453985eb007a455200ac40b0d16012c007800301e6035c8ec81e90cb619748c886d7113e21dc01a93370dfe15dc21a892510ba0f5c00a897d16f100d64538871113a45b406593a1010500be0078c9f0e1600d2012c0c90006038c32d865d23223884711800f15da009c8918025005e03cc280915122a61cf464f8ca9006b102c9cc402f80061424307920e804f47640cd40259fb60e341c7912300d242ea00ec005003a011c07a4023812e0114396807100460eb464788951921008e1d68c94800b004c008801d0d16249420d800480130024010c08101ed007664083ad183d00460178c86800737e432e919108fe004400e802126ee0bfc01181df03ba003c001827d16ca27ec5018a071412))) (q (ReplayFast.packedGroup 4 0x1204075800d18b60bbc1eb800a801b00040b5802d289205b40718481095a51344328f290096003415383d705e2002a008c00900960f7c62d81ab001b012c32d803b054d002e2178ef9015d00260008003009601fc2dd801322de006c8be40058b7645bc00e400181d6196c0258071000616b4002872d000203ac32e8007875a28044fc8009140d0006075865d0006012c038801f0002028c8ec80050e7203ac2d68007002e016c079868b00ca00340058011002a00cc00c802901ae01ec0a2857b0142052c13e80570205005639c80dd0045004600180050e7216b402580710002028c003801700b6007c3458015001b47640768419010e107c0628a7a800b0014025802123b231c40384005804a00dc000800d0e62009c00280030096025401b85ad07b200441eb80991c062244197886b139e49644c140278002009401b801d0002009438e803722de073a006c0250002000c2df871d0006012c03686a90ed616ac704892716fa0034047836b0151008601280370002012c0098021013615fc01280370002000c284853100ca1dac34b85010d8616fc00185ad0096031403880a30bb20892012c053141100860cb809e803b012c009c01701e5002634580b6800f14c432c80f28003002400185bd0002012c0d580130062196c32e938b03ae) (q (ReplayFast.packedGroup 2 0xc00585bb001200042cc804d23b200140b392eb003a02c48fc93df009601c40038105038202b435640078096000c00585bb00e2013400091d9000a007403293df0b2a16b4192808f0e62001a002c003000a002e000816d02d60384015827d000221940b680e302d600b4a2484ad289a3ca4004804b0022) (ReplayFast.packedGroup 0 0xf01de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37991 : (runProg 6 (evenMask 217) (s37991,get4 s37991 0) p37991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h111 h115 h116 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s37991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,Z7326,(R u1 Z4 1)⟩,⟨(R Z808 u96 96),(R (R Z4807 u12 12) u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1601 u96 96),(R (R Z5358 u100 100) u115 115),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2463,(R Z6337 u111 111),Z2463,Z2463⟩⟩,⟨⟨(R Z190 u100 100),Z3784,Z7538,(R Z190 u100 100)⟩,⟨Z971,(R (R Z4898 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1817 u115 115),Z5475,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2771 u125 125),Z6807,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4017 u12 12) u76 76),Z7714,(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),Z5030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),(R Z5664 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6927,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,(R (R Z4733 u12 12) u76 76),Z623,Z623⟩,⟨(R u94 Z1331 94),Z5225,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2194,Z5785,Z2194,Z2194⟩,⟨Z3384,Z7121,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3656,Z7405,(R u65 Z25 65)⟩,⟨Z859,(R (R (R Z4839 u12 12) u76 76) u100 100),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5385 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z6637,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z272,Z3828,Z7584,Z272⟩,⟨(R u116 Z1009 116),Z4933,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1879,(R Z5499 u115 115),Z1879,Z1879⟩,⟨Z2831,Z6835,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z415 65),Z4154,Z7777,(R u65 Z415 65)⟩,⟨Z1182,(R Z5061 u100 100),Z1182,Z1182⟩,⟨Z2054,(R (R Z5682 u100 100) u115 115),Z2054,Z2054⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6978,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z654,(R (R Z4751 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1388 u92 92),Z5264,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2236 u111 111),Z5817,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3443,Z7163,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7460,(R u1 Z42 1)⟩,⟨Z901,(R (R Z4859 u12 12) u76 76),Z901,Z901⟩,⟨Z1726,(R Z5411 u115 115),Z1726,Z1726⟩,⟨Z2596,Z6739,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),Z3875,Z7619,(R u7 Z312 7)⟩,⟨Z1067,Z4960,Z1067,Z1067⟩,⟨Z1923,Z5539,Z1923,Z1923⟩,⟨(R Z2873 u115 115),Z6865,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z472,Z4274,Z7803,Z472⟩,⟨(R Z1229 u96 96),(R Z5128 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2089 57),(R Z5702 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3233 u64 64),Z7047,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4769 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1471 u30 30),Z5288,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,(R Z5846 u115 115),Z2295,Z2295⟩,⟨Z3489,Z7242,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,(R (R Z4877 u12 12) u76 76),Z926,Z926⟩,⟨(R Z1764 u100 100),(R (R Z5449 u100 100) u115 115),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2719,Z6782,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3978 u12 12) u76 76),Z7673,(R u71 Z330 71)⟩,⟨(R Z1102 u30 30),Z5002,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5572 u115 115),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6893,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z531,(R Z4471 u100 100),Z531,Z531⟩,⟨(R u121 Z1270 121),Z5179,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z5749,Z2145,Z2145⟩,⟨Z3326,Z7075,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4788 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5315 u100 100),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2406,Z6031,Z2406,Z2406⟩,⟨Z3534,(R Z7280 u111 111),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7364,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4812 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1605,Z5367,Z1605,Z1605⟩,⟨(R Z2479 u64 64),Z6469,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R Z7543 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4906,Z976,Z976⟩,⟨Z1823,Z5480,Z1823,Z1823⟩,⟨(R u62 Z2781 62),Z6813,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4028 u12 12) u76 76),(R Z7720 u111 111),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),Z5038,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5668 u100 100),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6935,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z632,(R (R Z4737 u12 12) u76 76),Z632,Z632⟩,⟨(R u28 Z1343 28),(R Z5247 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2206,Z5793,Z2206,Z2206⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z7423,(R u65 Z30 65)⟩,⟨Z877,(R (R (R Z4843 u12 12) u76 76) u100 100),Z877,Z877⟩,⟨(R u65 Z1698 65),Z5391,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6713,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z3833,Z7599,Z291⟩,⟨Z1023,Z4941,Z1023,Z1023⟩,⟨Z1895,Z5507,Z1895,Z1895⟩,⟨Z2842,Z6850,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z424 65),Z4178,Z7782,(R u65 Z424 65)⟩,⟨(R u32 Z1193 32),Z5078,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2070,(R Z5687 u100 100),Z2070,Z2070⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7003,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4756 u12 12) u76 76) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1392 u92 92),Z5271,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2240 u111 111),Z5824,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3449,Z7195,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z7467,(R u65 Z62 65)⟩,⟨Z905,(R (R (R Z4863 u12 12) u76 76) u115 115),Z905,Z905⟩,⟨Z1735,Z5421,Z1735,Z1735⟩,⟨Z2630,Z6743,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z317 7),Z3879,Z7637,(R u7 Z317 7)⟩,⟨Z1074,Z4965,Z1074,Z1074⟩,⟨Z1931,(R Z5546 u115 115),Z1931,Z1931⟩,⟨(R Z2877 u115 115),Z6873,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z486,(R Z4294 u115 115),Z7818,Z486⟩,⟨(R Z1233 u96 96),(R Z5132 u100 100),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2100 57),Z5711,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7056,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4774 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1479 94),(R Z5293 u115 115),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2318 u46 46),(R Z5853 u115 115),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3500,Z7259,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,Z7508,(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R (R Z4883 u12 12) u76 76),Z941,Z941⟩,⟨Z1773,Z5454,Z1773,Z1773⟩,⟨Z2738,Z6788,Z2738,Z2738⟩⟩,⟨⟨Z334,(R (R Z3986 u12 12) u76 76),Z7697,Z334⟩,⟨(R u94 Z1110 94),Z5008,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u7 Z1981 7),(R Z5577 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z6897,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4489 u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1277 121),Z5202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2160,(R Z5763 u115 115),Z2160,Z2160⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R Z4792 u12 12) u76 76),Z758,Z758⟩,⟨(R u32 Z1556 32),(R Z5322 u115 115),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2412,Z6143,Z2412,Z2412⟩,⟨Z3566,Z7294,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,Z7377,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z4818 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5373,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6569,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3818,(R Z7554 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z984 28),Z4913,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1831,(R Z5489 u115 115),Z1831,Z1831⟩,⟨(R u62 Z2789 62),Z6821,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4040 u12 12) u76 76),(R Z7727 u111 111),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5046,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z5673 u100 100),Z2041,Z2041⟩,⟨Z3018,Z6940,Z3018,Z3018⟩⟩,⟨⟨Z644,(R (R Z4742 u12 12) u76 76),Z644,Z644⟩,⟨(R u28 Z1350 28),(R Z5252 u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2213,Z5799,Z2213,Z2213⟩,⟨Z3415,Z7146,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,Z7440,(R u65 Z34 65)⟩,⟨Z885,(R (R (R Z4848 u12 12) u76 76) u100 100),Z885,Z885⟩,⟨(R u65 Z1704 65),Z5399,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2579,Z6719,Z2579,Z2579⟩⟩,⟨⟨Z297,Z3840,Z7606,Z297⟩,⟨Z1044,(R Z4947 u115 115),Z1044,Z1044⟩,⟨Z1902,(R Z5524 u100 100),Z1902,Z1902⟩,⟨Z2853,Z6855,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z431 65),(R Z4208 u100 100),(R Z7788 u111 111),(R u65 Z431 65)⟩,⟨(R u32 Z1199 32),Z5088,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2077 u100 100),(R Z5692 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7016,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z680,(R (R Z4760 u12 12) u76 76),Z680,Z680⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5276,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2244,Z5834,Z2244,Z2244⟩,⟨Z3456,Z7218,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7473,(R u65 Z66 65)⟩,⟨Z911,(R (R Z4868 u12 12) u76 76),Z911,Z911⟩,⟨Z1755,(R Z5426 u115 115),Z1755,Z1755⟩,⟨(R Z2635 u52 52),Z6757,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,Z7656,(R u71 Z321 71)⟩,⟨Z1079,(R Z4991 u100 100),Z1079,Z1079⟩,⟨(R Z1949 u46 46),Z5558,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6884,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4334,(R Z7827 u111 111),(R Z490 u76 76)⟩,⟨(R u57 Z1242 57),Z5138,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z5732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z7062,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4778 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R Z5298 u115 115),Z1487,Z1487⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5859,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3506,Z7265,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3762,Z7517,(R Z162 u12 12)⟩,⟨Z945,(R (R Z4888 u12 12) u76 76),Z945,Z945⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨Z2757,Z6795,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3994 u12 12) u76 76),(R Z7702 u111 111),(R u7 Z338 7)⟩,⟨(R u94 Z1119 94),Z5013,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u7 Z1990 7),(R Z5653 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z6911,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z599,Z4532,Z599,Z599⟩,⟨Z1288,Z5208,Z1288,Z1288⟩,⟨Z2166,(R Z5774 u115 115),Z2166,Z2166⟩,⟨Z3359,Z7090,Z3359,Z3359⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4796 u12 12) u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1579,Z5332,Z1579,Z1579⟩,⟨Z2420,Z6313,Z2420,Z2420⟩,⟨Z3589,Z7299,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7385 u111 111),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R (R Z4822 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z5378,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z6585,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3824,Z7580,Z267⟩,⟨Z1002,Z4926,Z1002,Z1002⟩,⟨(R Z1842 u52 52),(R Z5494 u115 115),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2826,Z6831,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4107,Z7772,(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5053,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2049,(R Z5677 u100 100),Z2049,Z2049⟩,⟨(R u57 Z3032 57),Z6965,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z650,(R (R (R Z4746 u12 12) u76 76) u115 115),Z650,Z650⟩,⟨Z1384,(R Z5257 u100 100),Z1384,Z1384⟩,⟨Z2224,Z5804,Z2224,Z2224⟩,⟨Z3425,Z7153,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7455,(R u1 Z38 1)⟩,⟨Z892,(R (R Z4853 u12 12) u76 76),Z892,Z892⟩,⟨Z1717,Z5405,Z1717,Z1717⟩,⟨Z2585,Z6726,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z305 7),Z3866,Z7613,(R u7 Z305 7)⟩,⟨Z1049,(R Z4954 u100 100),Z1049,Z1049⟩,⟨Z1919,(R Z5531 u100 100),Z1919,Z1919⟩,⟨Z2860,Z6859,Z2860,Z2860⟩⟩,⟨⟨Z459,Z4240,Z7798,Z459⟩,⟨Z1209,Z5101,Z1209,Z1209⟩,⟨(R Z2081 u100 100),(R Z5697 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3211,(R Z7024 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z689,(R (R Z4764 u12 12) u76 76),Z689,Z689⟩,⟨Z1461,Z5284,Z1461,Z1461⟩,⟨(R u124 Z2271 124),Z5840,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3470,Z7223,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,Z7478,(R u65 Z70 65)⟩,⟨Z915,(R (R Z4872 u12 12) u76 76),Z915,Z915⟩,⟨(R Z1759 u100 100),(R Z5445 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2705 116),Z6764,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3927 u100 100),Z7662,(R u71 Z326 71)⟩,⟨Z1086,(R Z4996 u100 100),Z1086,Z1086⟩,⟨Z1957,Z5565,Z1957,Z1957⟩,⟨(R u116 Z2910 116),Z6888,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4376 u100 100),(R Z7843 u111 111),(R Z514 u12 12)⟩,⟨(R u57 Z1253 57),Z5153,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z5742,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨Z728,(R (R Z4783 u12 12) u76 76),Z728,Z728⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5303 u115 115),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2402,Z5993,Z2402,Z2402⟩,⟨Z3522,Z7273,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3778,Z7532,(R Z166 u12 12)⟩,⟨(R Z967 u115 115),(R (R Z4893 u12 12) u76 76),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R Z1813 u100 100),Z5469,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6800,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4008 u12 12) u76 76),Z7707,(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5018,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R (R Z5658 u100 100) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z615,Z4619,Z615,Z615⟩,⟨(R Z1313 u30 30),(R Z5217 u115 115),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5779 u115 115),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3376,Z7111,Z3376,Z3376⟩⟩,⟨⟨Z799,(R (R Z4803 u12 12) u76 76),Z799,Z799⟩,⟨Z1595,(R Z5354 u100 100),Z1595,Z1595⟩,⟨Z2427,Z6325,Z2427,Z2427⟩,⟨Z3595,(R Z7304 u111 111),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,Z7336,(R u1 Z5 1)⟩,⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4808 u12 12) u76 76) u115 115),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1602 u96 96),(R Z5359 u100 100),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2472,Z6425,Z2472,Z2472⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3786,Z7539,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z972 28),(R (R Z4900 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1819,(R Z5476 u115 115),Z1819,Z1819⟩,⟨(R u62 Z2774 62),Z6810,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4019 u12 12) u76 76),(R Z7715 u111 111),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5032,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z5665 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6932,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z624,(R (R Z4734 u12 12) u76 76),Z624,Z624⟩,⟨(R (R Z1338 u92 92) u122 122),Z5229,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2196,Z5787,Z2196,Z2196⟩,⟨Z3385,Z7122,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3658,Z7412,(R u65 Z27 65)⟩,⟨Z864,(R (R (R Z4840 u12 12) u76 76) u100 100),Z864,Z864⟩,⟨(R u65 Z1692 65),Z5386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6639,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z286,Z3829,(R Z7585 u111 111),Z286⟩,⟨(R u116 Z1012 116),Z4934,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1885,(R Z5500 u115 115),Z1885,Z1885⟩,⟨Z2832,(R Z6836 u111 111),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),Z4168,Z7778,(R u65 Z418 65)⟩,⟨(R u32 Z1184 32),Z5067,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2055,(R Z5683 u100 100),Z2055,Z2055⟩,⟨(R u121 Z3056 121),Z6986,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z657,(R (R Z4752 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1389 u92 92),Z5265,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2237 u111 111),(R Z5818 u115 115),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3445,(R Z7167 u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7461,(R u1 Z43 1)⟩,⟨Z902,(R (R Z4860 u12 12) u76 76),Z902,Z902⟩,⟨Z1729,Z5414,Z1729,Z1729⟩,⟨(R u116 Z2602 116),Z6740,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3876,(R Z7620 u111 111),(R u7 Z314 7)⟩,⟨Z1070,(R Z4961 u115 115),Z1070,Z1070⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨(R Z2874 u115 115),(R Z6866 u111 111),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z473,Z4278,Z7808,Z473⟩,⟨(R Z1230 u96 96),(R Z5129 u100 100),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2091 57),(R Z5704 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3234 u64 64),Z7053,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4770 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1472 u30 30),Z5289,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2308,Z5847,Z2308,Z2308⟩,⟨Z3491,(R Z7245 u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,Z7496,(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R (R (R Z4878 u12 12) u76 76) u115 115),Z935,Z935⟩,⟨Z1765,(R Z5450 u100 100),Z1765,Z1765⟩,⟨Z2722,Z6785,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3979 u12 12) u76 76),Z7674,(R u71 Z331 71)⟩,⟨Z1103,Z5005,Z1103,Z1103⟩,⟨(R (R Z1975 u110 110) u118 118),Z5573,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2933 57),Z6894,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z535,(R Z4472 u100 100),Z535,Z535⟩,⟨(R u121 Z1271 121),Z5182,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z5751,Z2151,Z2151⟩,⟨Z3328,Z7076,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4789 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨Z2407,Z6067,Z2407,Z2407⟩,⟨Z3545,Z7282,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,Z7366,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5368 u115 115),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6471,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,Z7546,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z978 28),Z4907,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1825,Z5484,Z1825,Z1825⟩,⟨(R u62 Z2783 62),Z6814,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4030 u12 12) u76 76) u115 115),Z7722,(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5042 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2032,(R Z5669 u100 100),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6937,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z635,(R (R (R Z4739 u12 12) u76 76) u100 100),Z635,Z635⟩,⟨(R u28 Z1346 28),(R Z5248 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2207,Z5795,Z2207,Z2207⟩,⟨Z3410,Z7141,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z7428,(R u65 Z31 65)⟩,⟨Z879,(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),Z879,Z879⟩,⟨(R u65 Z1700 65),Z5393,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u115 115),Z6715,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨Z294,Z3835,Z7601,Z294⟩,⟨Z1025,Z4942,Z1025,Z1025⟩,⟨Z1897,(R Z5521 u100 100),Z1897,Z1897⟩,⟨Z2848,Z6851,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),Z4186,(R Z7784 u111 111),(R u65 Z427 65)⟩,⟨Z1195,Z5079,Z1195,Z1195⟩,⟨Z2071,(R (R Z5688 u100 100) u115 115),Z2071,Z2071⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7005,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4757 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1393,(R Z5272 u115 115),Z1393,Z1393⟩,⟨(R Z2241 u111 111),Z5825,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3451,Z7196,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7468,(R u65 Z63 65)⟩,⟨Z906,(R (R Z4864 u12 12) u76 76),Z906,Z906⟩,⟨Z1743,Z5422,Z1743,Z1743⟩,⟨Z2632,Z6753,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z3880,Z7639,(R u71 Z318 71)⟩,⟨Z1075,(R Z4967 u100 100),Z1075,Z1075⟩,⟨Z1937,Z5548,Z1937,Z1937⟩,⟨Z2878,Z6874,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u76 76),Z4299,(R Z7820 u111 111),(R Z487 u76 76)⟩,⟨(R Z1234 u96 96),(R (R Z5133 u100 100) u115 115),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2112 121),(R Z5712 u115 115),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7059,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4775 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1481 94),Z5294,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2320 u46 46),(R Z5854 u115 115),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3501,Z7261,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,Z7514,(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R (R (R Z4884 u12 12) u76 76) u115 115),Z942,Z942⟩,⟨Z1777,Z5458,Z1777,Z1777⟩,⟨Z2740,Z6792,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3988 u12 12) u76 76),Z7698,(R u7 Z335 7)⟩,⟨(R u94 Z1113 94),Z5009,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u7 Z1984 7),(R Z5580 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6898 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4500 u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5203 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),Z5765,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,Z7087,Z3353,Z3353⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4793 u12 12) u76 76),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1557 32),Z5323,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2413,Z6233,Z2413,Z2413⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7382,(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R (R Z4819 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5375,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6577,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,Z7556,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),Z4915,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1833,Z5490,Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z6823,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z386,(R (R Z4046 u12 12) u76 76),Z7769,Z386⟩,⟨(R u71 Z1167 71),(R Z5047 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,(R Z5674 u100 100),Z2042,Z2042⟩,⟨(R u57 Z3029 57),Z6941,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z646,(R (R Z4743 u12 12) u76 76),Z646,Z646⟩,⟨Z1358,(R (R Z5253 u100 100) u115 115),Z1358,Z1358⟩,⟨Z2217,Z5801,Z2217,Z2217⟩,⟨Z3418,Z7147,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3675,(R Z7441 u111 111),Z35⟩,⟨Z887,(R (R Z4849 u12 12) u76 76),Z887,Z887⟩,⟨Z1706,Z5402,Z1706,Z1706⟩,⟨(R Z2581 u52 52),Z6720,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z298,Z3841,Z7607,Z298⟩,⟨Z1046,Z4948,Z1046,Z1046⟩,⟨Z1903,(R Z5526 u100 100),Z1903,Z1903⟩,⟨Z2854,Z6856,Z2854,Z2854⟩⟩,⟨⟨Z436,Z4212,Z7790,Z436⟩,⟨(R u32 Z1200 32),(R Z5090 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2078 u100 100),(R (R Z5693 u100 100) u115 115),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7017,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4761 u12 12) u76 76),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z5279,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨Z2247,Z5836,Z2247,Z2247⟩,⟨Z3458,Z7219,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7474,(R u65 Z67 65)⟩,⟨Z912,(R (R Z4869 u12 12) u76 76),Z912,Z912⟩,⟨Z1756,Z5427,Z1756,Z1756⟩,⟨(R Z2637 u52 52),Z6758,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,(R Z7657 u111 111),(R u71 Z322 71)⟩,⟨Z1080,(R Z4992 u100 100),Z1080,Z1080⟩,⟨(R Z1950 u46 46),Z5560,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6885,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z491,(R Z4350 u115 115),Z7829,Z491⟩,⟨(R u57 Z1244 57),Z5142,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),(R Z5738 u115 115),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,Z7063,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1499 u125 125),Z5299,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5861,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3517,Z7266,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,Z7518,(R Z163 u12 12)⟩,⟨Z948,(R (R (R Z4889 u12 12) u76 76) u115 115),Z948,Z948⟩,⟨Z1790,Z5466,Z1790,Z1790⟩,⟨Z2758,Z6797,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3996 u12 12) u76 76),Z7704,(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),Z5015,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5654 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z6918,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z602,Z4540,Z602,Z602⟩,⟨(R u28 Z1290 28),(R Z5210 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2171,Z5775,Z2171,Z2171⟩,⟨Z3372,(R Z7092 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4798 u12 12) u76 76),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1591,Z5334,Z1591,Z1591⟩,⟨Z2423,Z6315,Z2423,Z2423⟩,⟨Z3591,Z7300,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7398,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R Z4823 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1672 1),Z5379,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6609,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3825,Z7581,Z268⟩,⟨(R u116 Z1003 116),Z4927,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1843 u52 52),Z5495,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2827,Z6832,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),Z4128,(R Z7773 u111 111),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5055,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2050,(R Z5679 u100 100),Z2050,Z2050⟩,⟨(R u57 Z3033 57),Z6975,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z651,(R (R Z4747 u12 12) u76 76),Z651,Z651⟩,⟨Z1385,Z5258,Z1385,Z1385⟩,⟨Z2225,Z5806,Z2225,Z2225⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7456,(R u1 Z39 1)⟩,⟨Z894,(R (R (R Z4854 u12 12) u76 76) u115 115),Z894,Z894⟩,⟨Z1720,Z5407,Z1720,Z1720⟩,⟨(R Z2586 u52 52),Z6732,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,Z7614,(R u7 Z306 7)⟩,⟨Z1056,Z4955,Z1056,Z1056⟩,⟨Z1920,Z5532,Z1920,Z1920⟩,⟨Z2865,(R Z6860 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R Z461 u12 12),Z4258,Z7799,(R Z461 u12 12)⟩,⟨Z1220,(R Z5103 u100 100),Z1220,Z1220⟩,⟨(R Z2082 u100 100),(R (R Z5698 u100 100) u115 115),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3228,Z7026,Z3228,Z3228⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4765 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1464,Z5285,Z1464,Z1464⟩,⟨(R u124 Z2274 124),Z5842,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3471,Z7232,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7482,(R u65 Z71 65)⟩,⟨Z916,(R (R Z4873 u12 12) u76 76),Z916,Z916⟩,⟨(R Z1760 u100 100),(R Z5446 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6773,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3973 u12 12) u76 76),Z7667,(R u71 Z327 71)⟩,⟨Z1088,(R (R Z4997 u100 100) u115 115),Z1088,Z1088⟩,⟨Z1963,Z5566,Z1963,Z1963⟩,⟨(R u116 Z2911 116),Z6889,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z515 u12 12),Z4392,(R Z7847 u111 111),(R Z515 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5160 u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),(R Z5743 u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7071,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4784 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5304 u115 115),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2403,Z6005,Z2403,Z2403⟩,⟨Z3524,Z7274,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z179,Z3780,Z7533,Z179⟩,⟨(R Z968 u115 115),(R (R (R Z4894 u12 12) u76 76) u115 115),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5470,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6801,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4010 u12 12) u76 76),Z7708,(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5020,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5659 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2948 57),Z6924,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z618,Z4635,Z618,Z618⟩,⟨(R u94 Z1319 94),Z5218,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5780 u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4804 u12 12) u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1597,(R Z5355 u100 100),Z1597,Z1597⟩,⟨Z2454,Z6327,Z2454,Z2454⟩,⟨Z3596,Z7308,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7337,(R u1 Z6 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4809 u12 12) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1603 u96 96),(R Z5360 u100 100),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6427,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3787,Z7540,(R (R Z192 u76 76) u100 100)⟩,⟨Z973,(R (R Z4902 u12 12) u76 76),Z973,Z973⟩,⟨Z1820,Z5477,Z1820,Z1820⟩,⟨(R u62 Z2777 62),Z6811,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4022 u12 12) u76 76),Z7718,(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5033,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z5666 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6933,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,(R (R Z4735 u12 12) u76 76),Z625,Z625⟩,⟨Z1341,Z5232,Z1341,Z1341⟩,⟨Z2198,Z5790,Z2198,Z2198⟩,⟨Z3386,Z7137,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z7416,(R u65 Z28 65)⟩,⟨Z873,(R (R (R Z4841 u12 12) u76 76) u100 100),Z873,Z873⟩,⟨(R u65 Z1694 65),Z5387,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6673,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3830,Z7597,Z288⟩,⟨(R u116 Z1015 116),Z4936,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1893,(R Z5502 u115 115),Z1893,Z1893⟩,⟨Z2836,Z6848,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u115 115),(R Z7779 u111 111),(R u65 Z421 65)⟩,⟨(R u32 Z1187 32),Z5069,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2058,(R Z5684 u100 100),Z2058,Z2058⟩,⟨(R u121 Z3057 121),Z6988,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z663,(R (R Z4753 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1390 u92 92),Z5267,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2238 u111 111),Z5820,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3446,Z7173,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7462,(R u1 Z44 1)⟩,⟨Z903,(R (R Z4861 u12 12) u76 76),Z903,Z903⟩,⟨Z1732,Z5416,Z1732,Z1732⟩,⟨(R (R Z2611 u118 118) u122 122),Z6741,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3877,Z7622,(R u7 Z315 7)⟩,⟨Z1072,Z4962,Z1072,Z1072⟩,⟨Z1925,Z5543,Z1925,Z1925⟩,⟨Z2875,Z6869,Z2875,Z2875⟩⟩,⟨⟨Z476,Z4290,(R Z7809 u111 111),Z476⟩,⟨Z1231,(R Z5130 u100 100),Z1231,Z1231⟩,⟨(R u57 Z2093 57),(R Z5706 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3255,Z7054,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1475 94),Z5291,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,Z5849,Z2310,Z2310⟩,⟨Z3495,Z7257,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,Z7497,(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,(R (R Z4880 u12 12) u76 76),Z938,Z938⟩,⟨Z1768,(R Z5451 u100 100),Z1768,Z1768⟩,⟨Z2729,Z6786,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3980 u12 12) u76 76),(R Z7675 u111 111),(R u71 Z332 71)⟩,⟨(R u94 Z1104 94),Z5006,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5574,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2935 57),Z6895,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z538,(R Z4477 u100 100),Z538,Z538⟩,⟨(R u121 Z1274 121),(R Z5196 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u46 46),Z5758,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3335,Z7077,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4790 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 Z1554 32),Z5320,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2408,Z6077,Z2408,Z2408⟩,⟨Z3546,(R Z7284 u111 111),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3627,(R Z7367 u111 111),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z4816 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5369,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2498,Z6509,Z2498,Z2498⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R Z7549 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z981 28),(R Z4909 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1827,Z5487,Z1827,Z1827⟩,⟨(R u62 Z2786 62),(R Z6815 u111 111),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4036 u12 12) u76 76),Z7723,(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5043,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,(R Z5671 u100 100),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6938,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z638,(R (R Z4740 u12 12) u76 76),Z638,Z638⟩,⟨(R u28 Z1347 28),(R Z5249 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2210,Z5796,Z2210,Z2210⟩,⟨Z3412,(R Z7142 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7437,(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z4845 u12 12) u76 76) u100 100),Z882,Z882⟩,⟨(R u65 Z1701 65),Z5397,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6716,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3837,Z7604,Z295⟩,⟨Z1032,Z4944,Z1032,Z1032⟩,⟨Z1899,(R Z5522 u100 100),Z1899,Z1899⟩,⟨Z2849,Z6852,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z428 65),(R Z4205 u100 100),Z7786,(R u65 Z428 65)⟩,⟨(R u32 Z1196 32),Z5084,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2072,(R Z5689 u100 100),Z2072,Z2072⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7006 u111 111),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4758 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5273,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2242,Z5827,Z2242,Z2242⟩,⟨Z3452,Z7207,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,Z7469,(R u65 Z64 65)⟩,⟨Z909,(R (R Z4865 u12 12) u76 76),Z909,Z909⟩,⟨Z1744,Z5423,Z1744,Z1744⟩,⟨Z2633,Z6755,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z319 71),Z3881,Z7652,(R u71 Z319 71)⟩,⟨Z1076,Z4976,Z1076,Z1076⟩,⟨(R Z1945 u46 46),Z5550,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2888,(R Z6875 u111 111),Z2888,Z2888⟩⟩,⟨⟨(R Z488 u76 76),Z4302,Z7823,(R Z488 u76 76)⟩,⟨Z1235,(R Z5134 u100 100),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z5713,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7060,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4776 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5295,Z1484,Z1484⟩,⟨Z2339,(R Z5856 u115 115),Z2339,Z2339⟩,⟨Z3503,(R Z7262 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,Z7515,(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z4885 u12 12) u76 76),Z943,Z943⟩,⟨Z1782,Z5460,Z1782,Z1782⟩,⟨Z2741,Z6793,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3990 u12 12) u76 76),Z7699,(R u7 Z336 7)⟩,⟨Z1114,Z5011,Z1114,Z1114⟩,⟨(R u7 Z1986 7),Z5581,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4501 u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1280 121),Z5204,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u46 46),Z5768,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,Z7088,Z3355,Z3355⟩⟩,⟨⟨(R u32 Z772 32),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1560 32),Z5324,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2415,Z6269,Z2415,Z2415⟩,⟨Z3570,Z7296,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7383,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R (R Z4820 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨(R (R Z2506 u110 110) u128 128),Z6579,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3822,Z7572,(R u71 (R u65 Z233 65) 71)⟩,⟨Z997,Z4917,Z997,Z997⟩,⟨Z1836,Z5491,Z1836,Z1836⟩,⟨(R u62 Z2792 62),Z6824,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z387,(R Z4075 u100 100),Z7770,Z387⟩,⟨(R u71 Z1169 71),(R Z5050 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R (R Z5675 u100 100) u115 115),Z2044,Z2044⟩,⟨(R u57 Z3030 57),Z6953,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z647,(R (R Z4744 u12 12) u76 76),Z647,Z647⟩,⟨Z1378,(R Z5254 u100 100),Z1378,Z1378⟩,⟨Z2219,(R Z5802 u115 115),Z2219,Z2219⟩,⟨Z3422,(R Z7149 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,Z7453,(R u1 Z36 1)⟩,⟨Z888,(R (R Z4850 u12 12) u76 76),Z888,Z888⟩,⟨Z1712,(R Z5403 u115 115),Z1712,Z1712⟩,⟨(R Z2582 u52 52),Z6723,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z302 7),Z3854,Z7608,(R u7 Z302 7)⟩,⟨Z1047,Z4951,Z1047,Z1047⟩,⟨Z1905,(R (R Z5527 u100 100) u115 115),Z1905,Z1905⟩,⟨Z2855,Z6857,Z2855,Z2855⟩⟩,⟨⟨Z440,Z4232,(R Z7791 u111 111),Z440⟩,⟨(R u32 Z1202 32),Z5092,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2079 u100 100),(R Z5694 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 Z3181 62),Z7022,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4762 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1447,(R Z5280 u115 115),Z1447,Z1447⟩,⟨Z2253,(R Z5838 u115 115),Z2253,Z2253⟩,⟨Z3467,Z7220,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7475,(R u65 Z68 65)⟩,⟨Z913,(R (R Z4870 u12 12) u76 76),Z913,Z913⟩,⟨Z1757,Z5428,Z1757,Z1757⟩,⟨(R Z2638 u52 52),Z6759,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,Z7659,(R u71 Z324 71)⟩,⟨Z1082,(R Z4993 u100 100),Z1082,Z1082⟩,⟨Z1951,Z5562,Z1951,Z1951⟩,⟨(R Z2902 u64 64),Z6886,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4358,(R Z7831 u111 111),(R Z492 u76 76)⟩,⟨(R u57 Z1245 57),Z5150,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),Z5739,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z7068,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4780 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5300,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5863 u115 115),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3519,Z7267,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3775,(R Z7519 u111 111),Z164⟩,⟨Z964,(R (R Z4890 u12 12) u76 76),Z964,Z964⟩,⟨Z1791,Z5467,Z1791,Z1791⟩,⟨Z2761,Z6798,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7705,(R u7 Z340 7)⟩,⟨Z1129,(R Z5016 u115 115),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z5655 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6919,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4575,Z609,Z609⟩,⟨(R u28 Z1291 28),Z5212,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2177,Z5776,Z2177,Z2177⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4799 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1592,(R Z5352 u100 100),Z1592,Z1592⟩,⟨Z2425,Z6321,Z2425,Z2425⟩,⟨Z3593,Z7301,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,Z7400,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R (R Z4825 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),Z5381,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6611,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3826,Z7582,Z269⟩,⟨(R u116 Z1006 116),Z4931,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1844 u52 52),Z5496,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2829,Z6833,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z405 1),Z4130,Z7775,(R u1 Z405 1)⟩,⟨(R u71 Z1175 71),Z5057,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z5680 u100 100),Z2052,Z2052⟩,⟨(R u124 (R u121 Z3045 121) 124),Z6976,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨Z652,(R (R Z4748 u12 12) u76 76),Z652,Z652⟩,⟨Z1386,Z5262,Z1386,Z1386⟩,⟨Z2230,(R Z5810 u115 115),Z2230,Z2230⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,Z7457,(R u1 Z40 1)⟩,⟨Z897,(R (R Z4856 u12 12) u76 76),Z897,Z897⟩,⟨Z1723,(R Z5408 u115 115),Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z6733,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3873,(R Z7615 u111 111),(R u7 Z308 7)⟩,⟨Z1058,Z4956,Z1058,Z1058⟩,⟨Z1921,Z5534,Z1921,Z1921⟩,⟨Z2866,Z6863,Z2866,Z2866⟩⟩,⟨⟨(R Z462 u12 12),(R Z4265 u100 100),(R Z7800 u111 111),(R Z462 u12 12)⟩,⟨Z1221,Z5114,Z1221,Z1221⟩,⟨Z2083,(R (R Z5699 u100 100) u115 115),Z2083,Z2083⟩,⟨Z3231,Z7037,Z3231,Z3231⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4767 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1469 u30 30),Z5286,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u124 Z2280 124),(R Z5843 u115 115),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3472,Z7239,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3750,(R Z7487 u111 111),Z87⟩,⟨Z917,(R (R Z4875 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1761 u100 100),(R Z5447 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6779,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3975 u12 12) u76 76),Z7668,(R u71 Z328 71)⟩,⟨(R Z1098 u30 30),(R Z4998 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5568,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2914,Z6890,Z2914,Z2914⟩⟩,⟨⟨(R Z518 u12 12),Z4408,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1265 121),Z5174,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,(R Z5744 u115 115),Z2131,Z2131⟩,⟨Z3323,Z7073,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4785 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5307,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2404,Z6007,Z2404,Z2404⟩,⟨Z3527,(R Z7275 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3782,Z7535,(R Z188 u76 76)⟩,⟨(R Z969 u115 115),(R (R (R Z4895 u12 12) u76 76) u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1815 u100 100) u115 115),Z5472,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6802,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4012 u12 12) u76 76),Z7712,(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5024 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5660 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6925,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4650,Z620,Z620⟩,⟨(R u94 Z1320 94),Z5221,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5782 u115 115),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3380,Z7113,Z3380,Z3380⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4805 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1598,(R Z5356 u100 100),Z1598,Z1598⟩,⟨Z2459,Z6329,Z2459,Z2459⟩,⟨Z3606,Z7309,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7347,(R u1 Z7 1)⟩,⟨Z811,(R (R Z4810 u12 12) u76 76),Z811,Z811⟩,⟨(R Z1604 u96 96),(R Z5362 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6457,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7541,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),Z4904,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1822,Z5478,Z1822,Z1822⟩,⟨(R u62 Z2780 62),Z6812,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4026 u12 12) u76 76),Z7719,(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z5036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R (R Z5667 u100 100) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,(R (R Z4736 u12 12) u76 76),Z629,Z629⟩,⟨(R u28 Z1342 28),Z5234,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2200,(R Z5791 u115 115),Z2200,Z2200⟩,⟨Z3388,Z7138,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z7417,(R u65 Z29 65)⟩,⟨Z875,(R (R (R Z4842 u12 12) u76 76) u100 100),Z875,Z875⟩,⟨(R u65 Z1695 65),Z5389,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),(R Z6677 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z289,Z3831,Z7598,Z289⟩,⟨(R Z1017 u92 92),(R Z4940 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1894,Z5505,Z1894,Z1894⟩,⟨Z2839,Z6849,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),(R Z4172 u115 115),Z7781,(R u65 Z422 65)⟩,⟨(R u32 Z1191 32),(R Z5076 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2059,(R Z5686 u100 100),Z2059,Z2059⟩,⟨(R u121 Z3060 121),Z7001,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4754 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1391 u92 92),Z5270,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2239,(R Z5823 u115 115),Z2239,Z2239⟩,⟨Z3447,Z7182,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7463,(R u1 Z45 1)⟩,⟨Z904,(R (R Z4862 u12 12) u76 76),Z904,Z904⟩,⟨Z1734,(R Z5419 u100 100),Z1734,Z1734⟩,⟨Z2629,Z6742,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z316 7),Z3878,(R Z7624 u111 111),(R u7 Z316 7)⟩,⟨Z1073,Z4963,Z1073,Z1073⟩,⟨Z1928,Z5545,Z1928,Z1928⟩,⟨(R Z2876 u115 115),(R Z6871 u111 111),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z484,Z4292,Z7814,Z484⟩,⟨(R Z1232 u96 96),(R Z5131 u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2095 57),Z5709,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7055,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4773 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1476 94),Z5292,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2316 u46 46),Z5851,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,Z7506,(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,(R (R Z4882 u12 12) u76 76),Z940,Z940⟩,⟨Z1771,(R Z5453 u100 100),Z1771,Z1771⟩,⟨Z2735,Z6787,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3984 u12 12) u76 76),Z7677,(R u71 Z333 71)⟩,⟨(R u94 Z1107 94),(R Z5007 u115 115),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z6896,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4484 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1276 121),Z5198,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u46 46),Z5762,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3351,Z7078,Z3351,Z3351⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4791 u12 12) u76 76),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1555 32),Z5321,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2411,Z6111,Z2411,Z2411⟩,⟨Z3550,Z7293,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z7371,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R (R Z4817 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),Z5372,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6511,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,Z7552,(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,Z4910,Z982,Z982⟩,⟨Z1829,Z5488,Z1829,Z1829⟩,⟨(R u62 Z2787 62),Z6818,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4038 u12 12) u76 76),Z7726,(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5044,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z5672 u100 100),Z2038,Z2038⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6939,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z641,(R (R Z4741 u12 12) u76 76),Z641,Z641⟩,⟨(R u28 Z1349 28),(R Z5251 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2212,(R Z5797 u115 115),Z2212,Z2212⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,Z7438,(R u65 Z33 65)⟩,⟨Z884,(R (R (R Z4846 u12 12) u76 76) u100 100),Z884,Z884⟩,⟨(R u65 Z1703 65),(R Z5398 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2570,Z6717,Z2570,Z2570⟩⟩,⟨⟨Z296,Z3839,Z7605,Z296⟩,⟨Z1041,Z4946,Z1041,Z1041⟩,⟨Z1900,(R Z5523 u100 100),Z1900,Z1900⟩,⟨Z2851,(R Z6853 u111 111),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z430 65),(R Z4207 u100 100),Z7787,(R u65 Z430 65)⟩,⟨(R u32 Z1197 32),Z5087,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2076,(R Z5690 u100 100),Z2076,Z2076⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7010,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z679,(R (R Z4759 u12 12) u76 76),Z679,Z679⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5274,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2243,(R Z5831 u115 115),Z2243,Z2243⟩,⟨Z3454,Z7209,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7471 u111 111),(R u65 Z65 65)⟩,⟨Z910,(R (R Z4867 u12 12) u76 76),Z910,Z910⟩,⟨Z1746,Z5425,Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6756,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3882,Z7654,(R u71 Z320 71)⟩,⟨Z1077,Z4978,Z1077,Z1077⟩,⟨(R Z1948 u46 46),Z5553,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2894,(R Z6878 u111 111),Z2894,Z2894⟩⟩,⟨⟨(R Z489 u76 76),Z4310,(R Z7824 u111 111),(R Z489 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5137 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z5716,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3263 u111 111) u125 125),Z7061,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4777 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5297,Z1485,Z1485⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5857,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3505,Z7264,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3761,Z7516,Z141⟩,⟨Z944,(R (R Z4886 u12 12) u76 76),Z944,Z944⟩,⟨Z1787,Z5461,Z1787,Z1787⟩,⟨Z2744,Z6794,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3992 u12 12) u76 76),Z7701,(R u7 Z337 7)⟩,⟨(R u94 Z1116 94),Z5012,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u7 Z1987 7),Z5583,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z6901,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z545,(R Z4503 u100 100),Z545,Z545⟩,⟨Z1282,Z5207,Z1282,Z1282⟩,⟨Z2164,(R Z5769 u115 115),Z2164,Z2164⟩,⟨Z3357,Z7089,Z3357,Z3357⟩⟩,⟨⟨Z773,(R (R Z4795 u12 12) u76 76),Z773,Z773⟩,⟨Z1566,(R Z5328 u100 100),Z1566,Z1566⟩,⟨Z2417,Z6271,Z2417,Z2417⟩,⟨Z3585,Z7298,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7384,(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4821 u12 12) u76 76) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5377 u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6581,Z2507,Z2507⟩⟩,⟨⟨Z247,Z3823,Z7579,Z247⟩,⟨(R u116 Z1000 116),(R Z4925 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1839 u52 52),Z5493,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2825,Z6830,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4076 u100 100),Z7771,(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5051,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z5676 u100 100),Z2047,Z2047⟩,⟨(R u57 Z3031 57),Z6955,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z649,(R (R Z4745 u12 12) u76 76),Z649,Z649⟩,⟨Z1379,(R Z5255 u100 100),Z1379,Z1379⟩,⟨Z2223,Z5803,Z2223,Z2223⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7454,(R u1 Z37 1)⟩,⟨Z891,(R (R Z4852 u12 12) u76 76),Z891,Z891⟩,⟨Z1715,Z5404,Z1715,Z1715⟩,⟨(R Z2584 u52 52),Z6725,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3861,Z7612,(R u7 Z304 7)⟩,⟨Z1048,Z4952,Z1048,Z1048⟩,⟨Z1914,(R Z5529 u100 100),Z1914,Z1914⟩,⟨Z2859,Z6858,Z2859,Z2859⟩⟩,⟨⟨Z450,(R Z4234 u115 115),Z7793,Z450⟩,⟨Z1205,Z5096,Z1205,Z1205⟩,⟨Z2080,(R Z5695 u100 100),Z2080,Z2080⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7023,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u94 Z686 94),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1458,Z5281,Z1458,Z1458⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨Z3469,Z7221,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7476 u111 111),(R u65 Z69 65)⟩,⟨Z914,(R (R (R Z4871 u12 12) u76 76) u115 115),Z914,Z914⟩,⟨Z1758,(R Z5444 u100 100),Z1758,Z1758⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6761 u111 111),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u71 Z325 71),Z3886,Z7661,(R u71 Z325 71)⟩,⟨Z1083,(R Z4995 u100 100),Z1083,Z1083⟩,⟨Z1954,Z5563,Z1954,Z1954⟩,⟨(R (R Z2904 u52 52) u64 64),Z6887,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z493,Z4366,(R Z7834 u111 111),Z493⟩,⟨(R u57 Z1248 57),Z5151,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,Z7069,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4781 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5302,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5870,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3521,Z7272,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3776,Z7531,(R Z165 u12 12)⟩,⟨(R Z966 u115 115),(R (R Z4891 u12 12) u76 76),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1802,(R Z5468 u115 115),Z1802,Z1802⟩,⟨Z2764,Z6799,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4004 u12 12) u76 76) u100 100),Z7706,(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5017,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5657 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z611,Z4598,Z611,Z611⟩,⟨(R u28 Z1302 28),Z5216,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5778,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩,⟨⟨Z788,(R (R (R Z4801 u12 12) u76 76) u100 100),Z788,Z788⟩,⟨Z1594,(R Z5353 u100 100),Z1594,Z1594⟩,⟨Z2426,Z6323,Z2426,Z2426⟩,⟨Z3594,Z7302,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,Z7404,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1680,Z5384,Z1680,Z1680⟩,⟨(R u57 Z2521 57),Z6635,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z270,Z3827,Z7583,Z270⟩,⟨Z1008,(R Z4932 u115 115),Z1008,Z1008⟩,⟨Z1871,Z5498,Z1871,Z1871⟩,⟨Z2830,Z6834,Z2830,Z2830⟩⟩,⟨⟨Z410,(R Z4142 u100 100),Z7776,Z410⟩,⟨Z1177,Z5058,Z1177,Z1177⟩,⟨Z2053,(R Z5681 u100 100),Z2053,Z2053⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6977,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z653,(R (R Z4750 u12 12) u76 76),Z653,Z653⟩,⟨Z1387,(R Z5263 u115 115),Z1387,Z1387⟩,⟨Z2235,Z5815,Z2235,Z2235⟩,⟨Z3441,Z7162,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7458 u111 111),(R u1 Z41 1)⟩,⟨Z899,(R (R Z4858 u12 12) u76 76),Z899,Z899⟩,⟨Z1724,(R Z5409 u115 115),Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6737,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3874,Z7618,(R u7 Z309 7)⟩,⟨Z1062,Z4957,Z1062,Z1062⟩,⟨Z1922,Z5536,Z1922,Z1922⟩,⟨(R Z2872 u115 115),Z6864,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4267 u100 100),Z7802,(R Z464 u12 12)⟩,⟨Z1227,(R Z5127 u100 100),Z1227,Z1227⟩,⟨(R u57 Z2086 57),(R (R Z5701 u100 100) u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3232 u64 64),Z7045,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4768 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1470 u30 30),(R Z5287 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5844 u115 115),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3488,Z7241,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,Z7490,(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R (R Z4876 u12 12) u76 76),Z924,Z924⟩,⟨(R Z1762 u100 100),(R Z5448 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2715 u100 100) u115 115) 116),Z6780,(R u116 (R (R Z2715 u100 100) u115 115) 116),(R u116 (R (R Z2715 u100 100) u115 115) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3976 u12 12) u76 76),Z7672,(R u71 Z329 71)⟩,⟨(R Z1100 u30 30),(R Z4999 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1973 u118 118),Z5571,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u116 Z2923 116),Z6892,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z519,(R Z4469 u100 100),Z519,Z519⟩,⟨(R u121 Z1268 121),(R Z5178 u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z5747,Z2136,Z2136⟩,⟨Z3325,Z7074,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5309,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2405,Z6029,Z2405,Z2405⟩,⟨Z3531,Z7278,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3783,(R Z7536 u111 111),(R (R Z189 u76 76) u100 100)⟩,⟨Z970,(R (R (R Z4897 u12 12) u76 76) u115 115),Z970,Z970⟩,⟨(R (R Z1816 u100 100) u115 115),Z5474,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6803 u111 111),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4014 u12 12) u76 76),Z7713,(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5026,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),(R Z5663 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6926,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4690,Z621,Z621⟩,⟨Z1322,(R Z5223 u100 100),Z1322,Z1322⟩,⟨Z2189,Z5783,Z2189,Z2189⟩,⟨Z3382,Z7117,Z3382,Z3382⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4806 u12 12) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1600 u96 96),(R Z5357 u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2461,Z6333,Z2461,Z2461⟩,⟨Z3608,Z7314,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37991 ok37991)
