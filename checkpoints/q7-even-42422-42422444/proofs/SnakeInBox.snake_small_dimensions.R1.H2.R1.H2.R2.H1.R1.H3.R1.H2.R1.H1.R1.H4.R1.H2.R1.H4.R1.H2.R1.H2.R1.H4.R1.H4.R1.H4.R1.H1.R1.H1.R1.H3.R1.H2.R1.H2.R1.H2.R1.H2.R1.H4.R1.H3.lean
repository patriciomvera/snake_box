import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s27525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411430411) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 1144013269854912564) (lf 12282355879) (lf 12282355879)) (node (lf 15369674949) (lf 8560054939110678544396) (lf 15369674949) (lf 15369674949)) (lf 69826438291503)) (node (node (lf 139275) (lf 1035933474257109003) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1026922976333332538) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 891813892295540772) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17249018089)) (node (node (lf 14295408773) (lf 864791188308672536) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 136347495825480) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 3490073)) (node (node (lf 14966841503) (lf 7822284272944942678060) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 1103478676735262756) (lf 106115691372703) (lf 106115691372703)) (lf 1099005867797004484) (lf 3162443))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 9371981916323250487348) (lf 1515685) (lf 1515685)) (node (lf 57729259987013) (lf 6493992585651732906004) (lf 57729259987013) (lf 57729259987013)) (lf 62129856716849)) (node (node (lf 1695919) (lf 1035944469373550603) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 9150620990736868098106) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 8560081977201117233194) (lf 1728707) (lf 1728707)) (lf 141304358887647)) (node (node (lf 1269787) (lf 126450682888216) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8412724223781565628506) (lf 16711622837) (lf 16711622837)) (lf 140202833862863) (lf 3309863)) (node (node (lf 2617548835) (lf 954857686519414828) (lf 2617548835) (lf 2617548835)) (node (lf 9371806279240076607646) (lf 134705074077790) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 135805726957799) (lf 3391835))) (node (node (node (lf 1613957) (lf 981883680853491723) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 1035927976699035702) (lf 12550791339) (lf 12550791339)) (node (lf 14027415749) (lf 7453205266386399789082) (lf 14027415749) (lf 14027415749)) (lf 2023603)) (node (node (lf 11879587985) (lf 123152819290123) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 8412724209487914467392) (lf 12148170915) (lf 12148170915)) (node (lf 1728711) (lf 936857586492899398) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 12684894363) (lf 6715425585324827770924) (lf 12684894363) (lf 12684894363)) (node (lf 855787295844221082) (lf 9371972933313251541088) (lf 855787295844221082) (lf 855787295844221082)) (lf 141302345490641) (lf 3359031)) (node (node (lf 55528894275619) (lf 9371972904725949218860) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197630113) (lf 7231790286609372577804) (lf 141300197630113) (lf 141300197630113)) (lf 66528037642343) (lf 3457381))) (node (node (node (lf 1155211) (lf 100063074762763) (lf 1155211) (lf 1155211)) (node (lf 846771849111306380) (lf 9371954895824997842998) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449862223) (lf 828753601639006240) (lf 7449862223) (lf 7449862223)) (lf 17114800375)) (node (node (lf 12013756563) (lf 139646433361931) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1117009263874179144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833492) (lf 8191291228506517274698) (lf 16644833492) (lf 16644833492)) (lf 3260685)) (node (node (lf 6375612447) (lf 8264961094718503436332) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244527) (lf 1103473177566429196) (lf 35738356244527) (lf 35738356244527)) (lf 15504007363) (lf 3506497)) (node (node (lf 15369412773) (lf 837768491569725492) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 7305604284502109274124) (lf 15235326147) (lf 15235326147)) (lf 16040878251) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 125351036649479) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 8412697181293080428596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026937276495052932) (lf 882806691430170636) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911055)) (node (node (lf 647179) (lf 119852807815179) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 1144016568389795898) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 828755801064947750) (lf 15101206673) (lf 15101206673)) (lf 2105589)) (node (node (lf 30238247673875) (lf 100063074762776) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 9371927890719907987540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 69825498701903) (lf 3277083)) (node (node (lf 53330676293657) (lf 9150449846254446313516) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309487) (lf 1103509463061299236) (lf 105015911309487) (lf 105015911309487)) (lf 1099005867796758692) (lf 3490127))) (node (node (node (lf 1597603) (lf 1035922479140667403) (lf 1597603) (lf 1597603)) (node (lf 15637881009) (lf 7822257256844736544822) (lf 15637881009) (lf 15637881009)) (node (lf 1477237857751474246) (lf 7453250299084138692628) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 62129454063665)) (node (node (lf 3288473613) (lf 1008926169741606919) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1035933474257174592) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1044936280029069354) (lf 1744981) (lf 1744981)) (lf 140203773386943)) (node (node (lf 10404368998033136959498) (lf 1008926169741606936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638576050203) (lf 8486529214475047567450) (lf 34638576050203) (lf 34638576050203)) (lf 14967070879) (lf 3244331)) (node (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028256) (lf 1103509465343000646) (lf 175926223028256) (lf 175926223028256)) (lf 131407143526567) (lf 3162463))) (node (node (node (lf 11074183301) (lf 1035926877187244043) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8412670160794827784246) (lf 26941055131685) (lf 26941055131685)) (node (lf 114362766885004) (lf 6494019610548032061466) (lf 114362766885004) (lf 114362766885004)) (lf 1108019663920054450)) (node (node (lf 1543675923) (lf 125351842578443) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8486529200181396406336) (lf 12282388627) (lf 12282388627)) (node (lf 1826967) (lf 1044949475108126800) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 10805747853) (lf 8043591158634331406380) (lf 10805747853) (lf 10805747853)) (node (lf 12953559227) (lf 1144037459111051360) (lf 12953559227) (lf 12953559227)) (lf 141302345375905) (lf 3522871)) (node (node (lf 10773348923200854310916) (lf 1116987273641852972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595480224) (lf 8191020978444014092300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129454227529) (lf 3342697))) (node (node (node (lf 1155085) (lf 954865381221548043) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 9371972910223507357750) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 909828290536620064) (lf 14966989007) (lf 14966989007)) (lf 17114783975)) (node (node (lf 29138736029715) (lf 864785690750451736) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307581975) (lf 1117012562409111624) (lf 34638307581975) (lf 34638307581975)) (lf 1558297154224275530) (lf 3211535)) (node (node (lf 4228112407) (lf 9150404810258172526636) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 1103509461450686476) (lf 69823350956087) (lf 69823350956087)) (lf 1876069) (lf 3195205)) (node (node (lf 125906229436549) (lf 9371783757939645825076) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 6272613637970259607564) (lf 15235375299) (lf 15235375299)) (lf 15973761194) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 810742494416699403) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 8486511179185817124916) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 1044936278015803404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140203773452495)) (node (node (lf 1302673) (lf 126450682888203) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 8412697184591615311930) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933443) (lf 891813892429758502) (lf 5704933443) (lf 5704933443)) (lf 2089087)) (node (node (lf 10256632915856606773254) (lf 102262098051096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 1026937270790029396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12913153249393756454942) (lf 3277089)) (node (node (lf 12953329823) (lf 1026915279751938092) (lf 12953329823) (lf 12953329823)) (node (lf 140200551866527) (lf 1103478677137915946) (lf 140200551866527) (lf 140200551866527)) (lf 57731273252903) (lf 3260753))) (node (node (node (lf 2483134469) (lf 1116987273641295883) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 6272631657866327261206) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 679987)) (node (node (lf 5436219409) (lf 1035947767908483083) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8412670166292385923136) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 936849889374634032) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1148553160883421374)) (node (node (lf 12550627475) (lf 1144034160575987736) (lf 12550627475) (lf 12550627475)) (node (lf 1414162721943142426) (lf 1035947768579670106) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1843297) (lf 3244337)) (node (node (lf 11476983971) (lf 9371927868729675431980) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421857) (lf 5682263784414951669772) (lf 106115691421857) (lf 106115691421857)) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 319495) (lf 1144013269854748683) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 9371900852629469298742) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 8191120065332397817882) (lf 5436465227) (lf 5436465227)) (lf 2007221)) (node (node (lf 5570224147) (lf 1144039658134208523) (lf 5570224147) (lf 5570224147)) (node (lf 1482805) (lf 1035933474928508992) (lf 1482805) (lf 1482805)) (node (lf 14967005383) (lf 7674728344649111994430) (lf 14967005383) (lf 14967005383)) (lf 3350935)) (node (node (lf 103364831690900) (lf 810742498443296812) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953559221) (lf 1117018059967430756) (lf 12953559221) (lf 12953559221)) (lf 6778806339) (lf 3506491)) (node (node (lf 15369281699) (lf 7084369478396991160372) (lf 15369281699) (lf 15369281699)) (node (lf 4765294659) (lf 6272568601973985820684) (lf 4765294659) (lf 4765294659)) (lf 13282160193960349040712) (lf 3482023))) (node (node (node (lf 1206988890464952330) (lf 1035930175722176523) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 7449468971) (lf 1116992771199991862) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8191291205416773091360) (lf 16040714443) (lf 16040714443)) (lf 16577781943)) (node (node (lf 46732801122309) (lf 1026915279751708696) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 123152819290184) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12765570287405265141786) (lf 3326223)) (node (node (lf 10805829783) (lf 7822257251347178405932) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672815) (lf 1103489670777962516) (lf 69823216672815) (lf 69823216672815)) (lf 6778806309) (lf 3162439)) (node (node (lf 10846928735012479320070) (lf 8486367063997741006900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042021443) (lf 7453223273088327909388) (lf 55531042021443) (lf 55531042021443)) (lf 925741) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1204357) (lf 1204357)) (node (lf 15637880999) (lf 9150611980239078457396) (lf 15637880999) (lf 15637880999)) (node (lf 15503777987) (lf 8560199054298754662412) (lf 15503777987) (lf 15503777987)) (lf 7584211025)) (node (node (lf 1433739) (lf 9329049672) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678124) (lf 1008908578629353530) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698586323) (lf 1044936279760633894) (lf 14698586323) (lf 14698586323)) (lf 1720444884563509310)) (node (node (lf 18143619768341) (lf 1026926274868150296) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 9150621005030519259220) (lf 12953526455) (lf 12953526455)) (lf 123710025195727) (lf 3162407)) (node (node (lf 15101075617) (lf 1144008871808401452) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751548590) (lf 134702926594110) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 108203214782563847118798886) (lf 3424597))) (node (node (node (lf 4630814725) (lf 837768490630152203) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431523) (lf 864791191529979958) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663171) (lf 936849887629803542) (lf 1663171) (lf 1663171)) (lf 2007251)) (node (node (lf 14026940557) (lf 1144034160575987719) (lf 14026940557) (lf 14026940557)) (node (lf 3959840803) (lf 8412697187890150195264) (lf 3959840803) (lf 3959840803)) (node (lf 117112149942421) (lf 909831590682116158) (lf 117112149942421) (lf 117112149942421)) (lf 17249018081)) (node (node (lf 120409073868947) (lf 1144039658134208536) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276699) (lf 1144034160576168026) (lf 105015911276699) (lf 105015911276699)) (lf 193520556703776) (lf 3424565)) (node (node (lf 15235113123) (lf 9371954890327439704108) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744801) (lf 6272559594774731063308) (lf 141300197744801) (lf 141300197744801)) (lf 1908841) (lf 3490145))) (node (node (node (lf 106507) (lf 981884780365135883) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 981884781841825846) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 7453340374375221149722) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 9372062987713613070400) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843413) (lf 8191291221909447508030) (lf 1843413) (lf 1843413)) (lf 3383707)) (node (node (lf 1302559) (lf 7084369473998944649260) (lf 1302559) (lf 1302559)) (node (lf 1548469) (lf 1144040757645934694) (lf 1548469) (lf 1548469)) (lf 1876195) (lf 3350935)) (node (node (lf 12148121765) (lf 8486322028001467220020) (lf 12148121765) (lf 12148121765)) (node (lf 5570617411) (lf 6125012663782550487052) (lf 5570617411) (lf 5570617411)) (lf 16712016103) (lf 3506547))) (node (node (node (lf 11610988677) (lf 954868679756480523) (lf 11610988677) (lf 11610988677)) (node (lf 11879702699) (lf 7822284280641524072506) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 8560054952304818077732) (lf 53331750412361) (lf 53331750412361)) (lf 206716307161192)) (node (node (lf 12147925139) (lf 1026919677798285336) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 1144039658134208584) (lf 105015777091751) (lf 105015777091751)) (lf 122060489244874) (lf 3227927)) (node (node (lf 12819095707) (lf 837764096207568940) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 1103509462121775126) (lf 106115691405487) (lf 106115691405487)) (lf 6778560549) (lf 3293511)) (node (node (lf 88859811120685952352403462) (lf 1026919677798449204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910847266820) (lf 7010510422517748121612) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 62129856897103) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 119852807421959) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 8412670159695316156468) (lf 15503581351) (lf 15503581351)) (node (lf 14295801989) (lf 8781415867995595816972) (lf 14295801989) (lf 14295801989)) (lf 13503521126143398363182)) (node (node (lf 139271) (lf 105560632983563) (lf 139271) (lf 139271)) (node (lf 12819226795) (lf 1035930175722291258) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473473078771728) (lf 936849888569327652) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17249018041)) (node (node (lf 14295670933) (lf 954863182198259736) (lf 14295670933) (lf 14295670933)) (node (lf 105015642841239) (lf 139646433361992) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 8043645201829859950636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117047) (lf 134702523777060) (lf 140200686117047) (lf 140200686117047)) (lf 1099005867797004452) (lf 3195211))) (node (node (node (lf 1597579) (lf 1008900880973791243) (lf 1597579) (lf 1597579)) (node (lf 15637880997) (lf 1116991671688364084) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874311) (lf 828753600833699860) (lf 57729796874311) (lf 57729796874311)) (lf 7584161873)) (node (node (lf 927837191354318986) (lf 116555749425159) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12953460911) (lf 1116994970223247418) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 909828291207708714) (lf 1728659) (lf 1728659)) (lf 141304358887615)) (node (node (lf 50031738740763) (lf 7516782616) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 8486511200076538052698) (lf 16711688377) (lf 16711688377)) (lf 140202833862815) (lf 3326247)) (node (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 134705745166440) (lf 1581121) (lf 1581121)) (lf 131407277777095) (lf 3440987))) (node (node (node (lf 10000375941) (lf 981883684142137396) (lf 10000375941) (lf 10000375941)) (node (lf 12550758563) (lf 100063074910262) (lf 12550758563) (lf 12550758563)) (node (lf 14027415693) (lf 7453223280784909303834) (lf 14027415693) (lf 14027415693)) (lf 1859795)) (node (node (lf 14027071633) (lf 123154631360608) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 8486511185782886891584) (lf 12148170899) (lf 12148170899)) (node (lf 1728663) (lf 1044943977549987910) (lf 1728663) (lf 1728663)) (lf 3195139)) (node (node (lf 10403094669) (lf 7084360466799689891884) (lf 10403094669) (lf 10403094669)) (node (lf 855787295844155546) (lf 1035951067114553440) (lf 855787295844155546) (lf 855787295844155546)) (lf 17248821457) (lf 3408183)) (node (node (lf 29140078338053) (lf 1035922479812231212) (lf 29140078338053) (lf 29140078338053)) (node (lf 7121298999747529801888) (lf 7305577262904345001996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 62129454243913) (lf 3359079))) (node (node (node (lf 1269899) (lf 100064887177270) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 8486529194683838267446) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929465414) (lf 828755800662294560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16712130791)) (node (node (lf 14161240211) (lf 810742494416699416) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 1026940568519524424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1794139) (lf 3293453)) (node (node (lf 2080595991) (lf 8412535047308448284716) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956091) (lf 1103475376589717516) (lf 69823350956091) (lf 69823350956091)) (lf 15504007331) (lf 3522881)) (node (node (lf 15369281669) (lf 7822257255745224917044) (lf 15369281669) (lf 15369281669)) (node (lf 13624729795) (lf 7453178237092054122508) (lf 13624729795) (lf 13624729795)) (lf 16040681643) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 126450682494987) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 981883682330198068) (lf 12416508069) (lf 12416508069)) (node (lf 56629748359235) (lf 891813890684928012) (lf 56629748359235) (lf 56629748359235)) (lf 16040911023)) (node (node (lf 385031) (lf 125351037042695) (lf 385031) (lf 385031)) (node (lf 1450033) (lf 8412670162993851039802) (lf 1450033) (lf 1450033)) (node (lf 123159329751184) (lf 828759099599880230) (lf 123159329751184) (lf 123159329751184)) (lf 2105533)) (node (node (lf 30238650343447) (lf 1144014369366392856) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 8412724220483030745172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701855) (lf 3293467)) (node (node (lf 53330676293649) (lf 9371810775139363586092) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015911309471) (lf 1103478676869480486) (lf 105015911309471) (lf 105015911309471)) (lf 1892455) (lf 3178833))) (node (node (node (lf 873787397950750852) (lf 94565516541959) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1908913) (lf 8043618185729653817398) (lf 1908913) (lf 1908913)) (node (lf 1477237857751474244) (lf 936849887495585812) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 974931)) (node (node (lf 5435957261) (lf 1008926169741606923) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 105560633049152) (lf 12953460881) (lf 12953460881)) (node (lf 186922681647172) (lf 882806693846089776) (lf 186922681647172) (lf 186922681647172)) (lf 1153061708850118878)) (node (node (lf 10671579283) (lf 1026940568519524376) (lf 10671579283) (lf 10671579283)) (node (lf 1414164371814629418) (lf 1026940569324912730) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 17114587343) (lf 3309867)) (node (node (lf 11476967587) (lf 8486484153190006341676) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 1103509466014089296) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 135805726941383) (lf 3211615))) (node (node (node (lf 13221666949) (lf 98963563118599) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8486457137089800208438) (lf 26941055131661) (lf 26941055131661)) (node (lf 13960298636) (lf 7010528444612839030810) (lf 13960298636) (lf 13960298636)) (lf 2040053)) (node (node (lf 1812111379) (lf 125353654616164) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1026926275673751616) (lf 12550824099) (lf 12550824099)) (node (lf 2023623) (lf 1071971072872398928) (lf 2023623) (lf 2023623)) (lf 3293443)) (node (node (lf 12684894349) (lf 8264952087519248678956) (lf 12684894349) (lf 12684894349)) (node (lf 12685107381) (lf 1035953266137808996) (lf 12685107381) (lf 12685107381)) (lf 1153045214564843680) (lf 3359035)) (node (node (lf 10773348927598900822020) (lf 1144008871808729132) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933327044768) (lf 8559955859918876213260) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 66527500738633) (lf 3285391))) (node (node (node (lf 9887652990688889487364) (lf 981886979388424203) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1035927977370370102) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 936849888300892192) (lf 16040730831) (lf 16040730831)) (lf 2089207)) (node (node (lf 46732801122323) (lf 94562832187416) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579116744491030) (lf 1144034160575987784) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1558297154224275482) (lf 3244303)) (node (node (lf 6375596055) (lf 9371765739143089799212) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 1103472078591655956) (lf 69823216705591) (lf 69823216705591)) (lf 7047258211) (lf 3227973)) (node (node (lf 8412526040113556504708) (lf 864790089333997620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 6272631652368769122316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15973564586) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 810742500255236140) (lf 548899) (lf 548899)) (node (lf 1450151) (lf 1008905280094470196) (lf 1450151) (lf 1450151)) (node (lf 12027736546106405347334) (lf 1071957875780075532) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140203773452463)) (node (node (lf 1433745) (lf 126453166161992) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 981886980865081402) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586627) (lf 909828290939273254) (lf 6107586627) (lf 6107586627)) (lf 69826438225983)) (node (node (lf 12282159251) (lf 1144016568389681176) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 9150611997831264501844) (lf 106115288719541) (lf 106115288719541)) (lf 12913288357932668928030) (lf 3178789)) (node (node (lf 15100813471) (lf 1035922479140896812) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833775) (lf 134702523875376) (lf 140200551833775) (lf 140200551833775)) (lf 61029808365607) (lf 3342673))) (node (node (node (lf 4630618117) (lf 1116987274916986924) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 864791188845625398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 6493992586751244533782) (lf 14698537163) (lf 14698537163)) (lf 1666396739890462770)) (node (node (lf 1187981) (lf 1035947770391609434) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 954868681635692608) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 1044936280431722544) (lf 186922681532436) (lf 186922681532436)) (lf 17249067257)) (node (node (lf 14698111123) (lf 123152819290136) (lf 14698111123) (lf 14698111123)) (node (lf 11584834533905444192282) (lf 9150621008329054142554) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53332689952801) (lf 3309873)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 5903624713299868942348) (lf 106115691389105) (lf 106115691389105)) (lf 9076870068535266394278) (lf 3375457))) (node (node (node (lf 581639) (lf 837769590141796363) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 8265123229802647207990) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 7453277323980437848090) (lf 5436465223) (lf 5436465223)) (lf 2023543)) (node (node (lf 10134659219) (lf 126451354222603) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 9150620994035402981440) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967005335) (lf 8560172060188781084734) (lf 14967005335) (lf 14967005335)) (lf 3449251)) (node (node (lf 103364831690892) (lf 9150395803058917769260) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953559213) (lf 1144039658134306916) (lf 12953559213) (lf 12953559213)) (lf 6913024067) (lf 3522875)) (node (node (lf 99517413499043) (lf 819754093060210740) (lf 99517413499043) (lf 99517413499043)) (node (lf 5033730115) (lf 6493929530858903093260) (lf 5033730115) (lf 5033730115)) (lf 13282196222757368004680) (lf 3359091))) (node (node (node (lf 11611021453) (lf 102262098051083) (lf 11611021453) (lf 11611021453)) (node (lf 4228243495) (lf 1144014369366868022) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 828753601907441700) (lf 16040714439) (lf 16040714439)) (lf 2023607)) (node (node (lf 10182836929063844724740) (lf 94565516541976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503480342) (lf 1035953265466703944) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 122610245066907) (lf 3195157)) (node (node (lf 12819112095) (lf 8043618180232095678508) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672799) (lf 1103509461987557396) (lf 69823216672799) (lf 69823216672799)) (lf 7047258181) (lf 3211591)) (node (node (lf 10847144907794593103878) (lf 864790092018352180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 8560027917512914272268) (lf 55531042054213) (lf 55531042054213)) (lf 827437) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 94567328710700) (lf 1335429) (lf 1335429)) (node (lf 1908903) (lf 9371972909123995729972) (lf 1908903) (lf 1908903)) (node (lf 15503843527) (lf 8781559983183671934988) (lf 15503843527) (lf 15503843527)) (lf 7584210993)) (node (node (lf 1695883) (lf 981901273039798283) (lf 1695883) (lf 1695883)) (node (lf 11216124826914795126800) (lf 1026922977138868282) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 1071957877524906022) (lf 14295916739) (lf 14295916739)) (lf 1720444884026638398)) (node (node (lf 1261025489527685140) (lf 105560632983576) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 136902151184567) (lf 1117009263874408532) (lf 136902151184567) (lf 136902151184567)) (lf 140202833862875) (lf 3211559)) (node (node (lf 123708011454609) (lf 8043735273822407524396) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548574) (lf 134703329247300) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 108203214755541699262988326) (lf 3490133))) (node (node (node (lf 1155205) (lf 864790088797028363) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 9150449851752004452406) (lf 11611234467) (lf 11611234467)) (node (lf 1794251) (lf 7674701301061115166742) (lf 1794251) (lf 1794251)) (lf 2007219)) (node (node (lf 1319057) (lf 1144034160575987723) (lf 1319057) (lf 1319057)) (node (lf 3959840787) (lf 8486484164185122619456) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 936853188446388286) (lf 14295802005) (lf 14295802005)) (lf 17249018049)) (node (node (lf 8043618172539877081226) (lf 126451354222616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 9372063002007264231514) (lf 105015911211163) (lf 105015911211163)) (lf 15101321425) (lf 3473717)) (node (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557105825) (lf 6493920523659648335884) (lf 106115557105825) (lf 106115557105825)) (lf 62129454243941) (lf 3514795))) (node (node (node (lf 221195) (lf 1008906378532012043) (lf 221195) (lf 221195)) (node (lf 846773498580123812) (lf 9371927874227233570870) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 7674701303260138422298) (lf 6375989323) (lf 6375989323)) (lf 8523800679)) (node (node (lf 10403111059) (lf 1144040757645852683) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 1026937269984591944) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040021) (lf 8560226103384309628990) (lf 2040021) (lf 2040021)) (lf 3178765)) (node (node (lf 2214846491) (lf 819749695013699628) (lf 2214846491) (lf 2214846491)) (node (lf 1548461) (lf 9372063008604333998182) (lf 1548461) (lf 1548461)) (lf 15369789635) (lf 3375425)) (node (node (lf 11611185285) (lf 819754095744565300) (lf 11611185285) (lf 11611185285)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (lf 16712016101) (lf 3252619))) (node (node (node (lf 1155205) (lf 981890277923356683) (lf 1155205) (lf 1155205)) (node (lf 11879702695) (lf 8412580091001303466042) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 828759099465662500) (lf 62128917192777) (lf 62128917192777)) (lf 25233924214)) (node (node (lf 14295408787) (lf 1035926877187244056) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 126451354222664) (lf 105015777091735) (lf 105015777091735)) (lf 122060489244826) (lf 3277079)) (node (node (lf 14966579355) (lf 9150422824656682041388) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405471) (lf 134702523744288) (lf 106115691405471) (lf 106115691405471)) (lf 13134550210374361710628) (lf 3408201)) (node (node (lf 11745419427) (lf 1035926877187407924) (lf 11745419427) (lf 11745419427)) (node (lf 14295802051) (lf 7453232280287582666764) (lf 14295802051) (lf 14295802051)) (lf 62129856897071) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 119852807421963) (lf 286725) (lf 286725)) (node (lf 15503646887) (lf 954862084565925940) (lf 15503646887) (lf 15503646887)) (node (lf 15369543813) (lf 828759097855049740) (lf 15369543813) (lf 15369543813)) (lf 13503584177088541343790)) (node (node (lf 385041) (lf 105562445316160) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 102262098165818) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 1044936279626416164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712016057)) (node (node (lf 117110136283269) (lf 981884780365135896) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322647) (lf 1144050653250650184) (lf 135802505322647) (lf 135802505322647)) (lf 53332690034767) (lf 3195163)) (node (node (lf 1318945) (lf 8412580083304722071596) (lf 1318945) (lf 1318945)) (node (lf 140200686117039) (lf 1103489671851704356) (lf 140200686117039) (lf 140200686117039)) (lf 9003056068993060733092) (lf 3244363))) (node (node (node (lf 1335443) (lf 1026915279751708683) (lf 1335443) (lf 1335443)) (node (lf 1908901) (lf 1144013269855240244) (lf 1908901) (lf 1908901)) (node (lf 57729796874309) (lf 6494019607249497178132) (lf 57729796874309) (lf 57729796874309)) (lf 7584161841)) (node (node (lf 1187857) (lf 116555749425163) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 9372062984415078187066) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 936849888971980842) (lf 14698569923) (lf 14698569923)) (lf 141304358756543)) (node (node (lf 50031738707987) (lf 981901273039798296) (lf 50031738707987) (lf 50031738707987)) (node (lf 1116998273120780468) (lf 1008926170815397978) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14967070927) (lf 3162411)) (node (node (lf 2886000675) (lf 9371900847131911159852) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 134706147819630) (lf 35738356162593) (lf 35738356162593)) (lf 135805324288199) (lf 3490139))) (node (node (node (lf 11074117765) (lf 1026919677798285323) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 1116992771199664182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624713357) (lf 828753601236353050) (lf 13624713357) (lf 13624713357)) (lf 1859763)) (node (node (lf 14027202705) (lf 1035953265466703883) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 1008911877164236864) (lf 12550856883) (lf 12550856883)) (node (lf 1827015) (lf 1071965575314260038) (lf 1827015) (lf 1827015)) (lf 3227907)) (node (node (lf 12684845205) (lf 810742495758942252) (lf 12684845205) (lf 12684845205)) (node (lf 846779546229620890) (lf 9150621011627589025888) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101206689) (lf 3424567)) (node (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 7453151215494289850380) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 66527500755017) (lf 3457383))) (node (node (node (lf 1400971) (lf 1144014369366392843) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1026920778115612726) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 882806692772347936) (lf 14027448523) (lf 14027448523)) (lf 2040055)) (node (node (lf 7748434236364146507923) (lf 819749693805658136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1035947767908483144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 52232909905947) (lf 3326221)) (node (node (lf 4228112411) (lf 8486322023603420708908) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 1103478675124649996) (lf 35738356211759) (lf 35738356211759)) (lf 1859779) (lf 3547567)) (node (node (lf 99517413499013) (lf 8412553066105004310580) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 8191048000041778364428) (lf 14161600707) (lf 14161600707)) (lf 15235375275) (lf 3473785)))) (node (node (node (node (lf 548875) (lf 7516389387) (lf 548875) (lf 548875)) (node (lf 1368229) (lf 9371927873127721943092) (lf 1368229) (lf 1368229)) (node (lf 56630151028807) (lf 909828289194442764) (lf 56630151028807) (lf 56630151028807)) (lf 17114718415)) (node (node (lf 81605370723245044590002182) (lf 125351037042699) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 954865383100809274) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 855785095410728998) (lf 1728595) (lf 1728595)) (lf 2007229)) (node (node (lf 10256524826167014998022) (lf 864793387331960856) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076626847213796245654) (lf 1008922872280514644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825364451407) (lf 3178785)) (node (node (lf 10625756950164884619280) (lf 954857684640268332) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866551) (lf 134702523793446) (lf 140200551866551) (lf 140200551866551)) (lf 61029942616135) (lf 3211601))) (node (node (node (lf 1089541) (lf 94565516541963) (lf 1089541) (lf 1089541)) (node (lf 1908921) (lf 8412553067204515938358) (lf 1908921) (lf 1908921)) (node (lf 1663051) (lf 7674701299961603538964) (lf 1663051) (lf 1663051)) (lf 974899)) (node (node (lf 3288604689) (lf 1026940568519524363) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 1116998268757803072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922681647124) (lf 891813893100847152) (lf 186922681647124) (lf 186922681647124)) (lf 1153061708850118846)) (node (node (lf 12550660251) (lf 1035947767908483096) (lf 12550660251) (lf 12550660251)) (node (lf 1414164371814629402) (lf 9150612001129799385178) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 17114587295) (lf 3178801)) (node (node (lf 12013838499) (lf 981879284283686956) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 1103512766159634536) (lf 175926222913568) (lf 175926222913568)) (lf 135805726941351) (lf 3277151))) (node (node (node (lf 13221798021) (lf 98963563118603) (lf 13221798021) (lf 13221798021)) (node (lf 3288703019) (lf 954863184077553718) (lf 3288703019) (lf 3288703019)) (node (lf 13557596300) (lf 7453250302382673575962) (lf 13557596300) (lf 13557596300)) (lf 2007269)) (node (node (lf 5570207763) (lf 1117018059967332363) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 9150611986836148224064) (lf 12550824083) (lf 12550824083)) (node (lf 1630359) (lf 1071984267011932264) (lf 1630359) (lf 1630359)) (lf 3318163)) (node (node (lf 12684796045) (lf 8412526040109193527340) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 9150621013826612281444) (lf 12685107373) (lf 12685107373)) (lf 1859683) (lf 3391803)) (node (node (lf 11611185315) (lf 9372062976718496792620) (lf 11611185315) (lf 11611185315)) (node (lf 9445602263833815416992) (lf 8781316788803793485836) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 66528037642313) (lf 3309935))) (node (node (node (lf 1206973497100812292) (lf 981886982677020730) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449485359) (lf 9150620988537844842550) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 7674701306558673305632) (lf 13893198023) (lf 13893198023)) (lf 17114783927)) (node (node (lf 29138736029701) (lf 954857684640038936) (lf 29138736029701) (lf 29138736029701)) (node (lf 11437512784544503578662) (lf 1026943867054456904) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1558297154224209946) (lf 3260687)) (node (node (lf 6375858207) (lf 7084387488397454164012) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705583) (lf 1103478675661520916) (lf 69823216705583) (lf 69823216705583)) (lf 57731139264549) (lf 3293509)) (node (node (lf 1368103) (lf 8043645206227906461748) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 828752500785184780) (lf 1613893) (lf 1613893)) (lf 15168258218) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 8486529193584326639668) (lf 15637815463) (lf 15637815463)) (node (lf 12027736546106338197510) (lf 7453340366678639755276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1144045712428351662)) (node (node (lf 1695889) (lf 7516782599) (lf 1695889) (lf 1695889)) (node (lf 62126769446929) (lf 9371927876426256826426) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107586579) (lf 936849888703545382) (lf 6107586579) (lf 6107586579)) (lf 1720444884563640414)) (node (node (lf 12282224791) (lf 981890277923356696) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 9371972926716181774420) (lf 12416639157) (lf 12416639157)) (lf 12913288357382577569822) (lf 3195173)) (node (node (lf 12953329809) (lf 94565516771372) (lf 12953329809) (lf 12953329809)) (node (lf 140200551833759) (lf 1103489672657010736) (lf 140200551833759) (lf 140200551833759)) (lf 61029808136231) (lf 3375445))) (node (node (node (lf 2483200005) (lf 1144008871808172043) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 7822284278442500816950) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695947) (lf 828753600967917590) (lf 1695947) (lf 1695947)) (lf 2023669)) (node (node (lf 10805715085) (lf 119854284357643) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 9371900858127027437632) (lf 3557187619) (lf 3557187619)) (node (lf 14295916741) (lf 882809992917844030) (lf 14295916741) (lf 14295916741)) (lf 17249067233)) (node (node (lf 14698373275) (lf 125351842578456) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559963) (lf 9371981937213971415130) (lf 105016045559963) (lf 105016045559963)) (lf 193520556818512) (lf 3375413)) (node (node (lf 15235080355) (lf 1008900882047959084) (lf 15235080355) (lf 15235080355)) (node (lf 106115691323553) (lf 6051198665889813790732) (lf 106115691323553) (lf 106115691323553)) (lf 9076843046387410583718) (lf 3408225))) (node (node (node (lf 1179780) (lf 864791188308672523) (lf 1179780) (lf 1179780)) (node (lf 3288703013) (lf 8412697182392592056374) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 909828290133966874) (lf 6376005711) (lf 6376005711)) (lf 8523817079)) (node (node (lf 10403094675) (lf 126453166243942) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 1116998268758130752) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966907031) (lf 7674737351848366751806) (lf 14966907031) (lf 14966907031)) (lf 3514795)) (node (node (lf 103364428988556) (lf 9371756731943835041836) (lf 103364428988556) (lf 103364428988556)) (node (lf 1581245) (lf 9372063007504822370404) (lf 1581245) (lf 1581245)) (lf 6913024035) (lf 3309887)) (node (node (lf 125905692565667) (lf 7822239241346715402292) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570601027) (lf 7453160222693544607756) (lf 5570601027) (lf 5570601027)) (lf 136904835916005) (lf 3391859))) (node (node (node (lf 1187981) (lf 102263910432826) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 9372062982216054931510) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 828755800930730020) (lf 16040845519) (lf 16040845519)) (lf 2039929)) (node (node (lf 10182981044251920580612) (lf 1116987273641295896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091763) (lf 125351842578504) (lf 105015777091763) (lf 105015777091763)) (lf 122610245001371) (lf 3227925)) (node (node (lf 14966595743) (lf 8264979109117012951084) (lf 14966595743) (lf 14966595743)) (node (lf 96114251522628260181950494) (lf 1103478675795738646) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7047258149) (lf 3227975)) (node (node (lf 10847144912192639614982) (lf 9371810779537410097204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940559313576148996) (lf 8781388846397831544844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 954857684640038923) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 1035926877858742324) (lf 1450149) (lf 1450149)) (node (lf 126457663250626) (lf 7453178241490100633620) (lf 126457663250626) (lf 126457663250626)) (lf 62129856913489)) (node (node (lf 1433759) (lf 1026937269984591883) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 9150611983537613340730) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 7674701309857208188966) (lf 14295916691) (lf 14295916691)) (lf 141304358953183)) (node (node (lf 153933775577110) (lf 1144019866924613656) (lf 153933775577110) (lf 153933775577110)) (node (lf 16711622839) (lf 1144030862041284692) (lf 16711622839) (lf 16711622839)) (lf 15101321423) (lf 3227943)) (node (node (lf 1008911880453079184) (lf 8265096202707324796972) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751483038) (lf 134703463465030) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 131407277777123) (lf 3539285))) (node (node (node (lf 1220741) (lf 98965375221812) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 9371810780636921724982) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 8191291199919214952470) (lf 14698537163) (lf 14698537163)) (lf 2023651)) (node (node (lf 1450129) (lf 1144034161448697946) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 981890279399964736) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 1044939579503476798) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17248821441)) (node (node (lf 10805797013) (lf 136347495825432) (lf 10805797013) (lf 10805797013)) (node (lf 102816351084699) (lf 1026943867859796064) (lf 102816351084699) (lf 102816351084699)) (lf 17248821471) (lf 3506485)) (node (node (lf 1351717) (lf 1026915280557473836) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 828743704692031500) (lf 141300197695665) (lf 141300197695665)) (lf 66527500755045) (lf 3539297))) (node (node (node (lf 352267) (lf 1026920777309929483) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 8412724203990356328502) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 7453376403172240179226) (lf 6375989319) (lf 6375989319)) (lf 8523800631)) (node (node (lf 12013723795) (lf 136347495825419) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1035944469373550664) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040033) (lf 7674755370644922777670) (lf 2040033) (lf 2040033)) (lf 3195149)) (node (node (lf 2214846487) (lf 7822239236948668891180) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1144050653250650224) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3408193)) (node (node (lf 15369347237) (lf 9371765743541136310324) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 828747003226963980) (lf 13624713411) (lf 13624713411)) (lf 136355080093924) (lf 3375481))) (node (node (node (lf 11610988677) (lf 1008911876090232843) (lf 11610988677) (lf 11610988677)) (node (lf 12819243183) (lf 864793390553235514) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 8560081973902582349860) (lf 53331750363153) (lf 53331750363153)) (lf 25233924200)) (node (node (lf 117110136283283) (lf 98963563118616) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 1117019159478976584) (lf 135802505339063) (lf 135802505339063)) (lf 122060489179290) (lf 3293463)) (node (node (lf 12819095703) (lf 9371783753541599313964) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117051) (lf 1103509462792863776) (lf 140200686117051) (lf 140200686117051)) (lf 128108474425541) (lf 3424585)) (node (node (lf 12282290339) (lf 98963563282484) (lf 12282290339) (lf 12282290339)) (node (lf 15369543875) (lf 828755799320117260) (lf 15369543875) (lf 15369543875)) (lf 69826572574767) (lf 94560952975371))))) (node (node (node (node (node (lf 286727) (lf 123151744958475) (lf 286727) (lf 286727)) (node (lf 127005875298467) (lf 9371900851529957670964) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 8560081960708442816524) (lf 125908377182341) (lf 125908377182341)) (lf 17114718439)) (node (node (lf 385035) (lf 1144019866924613643) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 1116994970222919738) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 7674701308757696561188) (lf 15101206735) (lf 15101206735)) (lf 9445854497302812360888)) (node (node (lf 954862087049461892) (lf 1026920777309929496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 981901274516242516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 69825498701915) (lf 3244315)) (node (node (lf 53330676293663) (lf 864785693971841068) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117023) (lf 1103496268921569316) (lf 140200686117023) (lf 140200686117023)) (lf 1099004218327990436) (lf 3342667))) (node (node (node (lf 1597587) (lf 1026915282369413164) (lf 1597587) (lf 1597587)) (node (lf 1515697) (lf 837769591081353270) (lf 1515697) (lf 1515697)) (node (lf 1477237857281687620) (lf 828755799856988180) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 7583965233)) (node (node (lf 2214731789) (lf 1144030862041055243) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 1026926274868215872) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 999900283755282474) (lf 14698569875) (lf 14698569875)) (lf 140204310388959)) (node (node (lf 10404224882845061103626) (lf 116555749425176) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 9371954915616207143002) (lf 1531963) (lf 1531963)) (lf 17114587355) (lf 3195179)) (node (node (lf 3422871587) (lf 8265123224305089069100) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028272) (lf 1103509465208782916) (lf 175926223028272) (lf 175926223028272)) (lf 131407143526599) (lf 3539291))) (node (node (node (lf 13221601413) (lf 1026919680415924276) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1144014369366540342) (lf 1417261) (lf 1417261)) (node (lf 13960298692) (lf 7453232287984164061210) (lf 13960298692) (lf 13960298692)) (lf 1728691)) (node (node (lf 1204243) (lf 1035953267949748324) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9371954901322555981888) (lf 12282388643) (lf 12282388643)) (node (lf 2023647) (lf 999913478834339920) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 12684845197) (lf 7822230229749414133804) (lf 12684845197) (lf 12684845197)) (node (lf 855786745484361882) (lf 1117015860944175200) (lf 855786745484361882) (lf 855786745484361882)) (lf 17248821409) (lf 3473719)) (node (node (lf 55528894275589) (lf 9371981911925203976236) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602264933595545760) (lf 7674512144379207122956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 66528037642341) (lf 3309929))) (node (node (node (lf 1663115) (lf 864793387331960843) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 9150611981338590085174) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 891813892027105312) (lf 14027448519) (lf 14027448519)) (lf 16712130743)) (node (node (lf 1220629) (lf 837764092583575576) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 119854284357704) (lf 1499191) (lf 1499191)) (lf 52232909840411) (lf 3162383)) (node (node (lf 6375596059) (lf 819749697698054188) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 134702523580428) (lf 35738356211743) (lf 35738356211743)) (lf 1859747) (lf 3178821)) (node (node (lf 125905692565637) (lf 837768494254080052) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 8781343810401557757964) (lf 15235342531) (lf 15235342531)) (lf 15973761226) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 9329049624) (lf 286739) (lf 286739)) (node (lf 15637733541) (lf 8412724202890844700724) (lf 15637733541) (lf 15637733541)) (node (lf 12027628456416746422278) (lf 936849886958714892) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 17114718383)) (node (node (lf 1187979) (lf 125353654517832) (lf 1187979) (lf 1187979)) (node (lf 62126769446959) (lf 9371900854828492554298) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107603027) (lf 882806693175001126) (lf 6107603027) (lf 6107603027)) (lf 17181868220)) (node (node (lf 10256632912558071889926) (lf 1026922976333217816) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 8486529211176512684116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825364451359) (lf 3244321)) (node (node (lf 10625756967207516225552) (lf 981879282807144492) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200551866543) (lf 1103509463195516966) (lf 140200551866543) (lf 140200551866543)) (lf 61029942616103) (lf 3244369))) (node (node (node (lf 1409392645) (lf 94567329038380) (lf 1409392645) (lf 1409392645)) (node (lf 1044936280432230564) (lf 837769593765707830) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1486230763019452426) (lf 8191291198819703324692) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 811059)) (node (node (lf 5436088337) (lf 1026940571136852058) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1144019866924679232) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 909828291610361904) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1153061708849987774)) (node (node (lf 14698143899) (lf 119854284357656) (lf 14698143899) (lf 14698143899)) (node (lf 1414164371814563866) (lf 9371972930014716657754) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9371954918371161129118) (lf 3211569)) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421873) (lf 5534689831825006821388) (lf 106115691421873) (lf 106115691421873)) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 188423) (lf 98965375549492) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 9150539923744552026166) (lf 24741897609229) (lf 24741897609229)) (node (lf 13960249484) (lf 7674611231267590848538) (lf 13960249484) (lf 13960249484)) (lf 2007253)) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 9371972915721065496640) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2023575) (lf 7305793463174249873470) (lf 2023575) (lf 2023575)) (lf 3326211)) (node (node (lf 87971266199692) (lf 8486313016404165951532) (lf 87971266199692) (lf 87971266199692)) (node (lf 1548475) (lf 9371981942711529554020) (lf 1548475) (lf 1548475)) (lf 6913040483) (lf 3440955)) (node (node (lf 12148056227) (lf 6863008549512073887796) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 6051207673089068548108) (lf 1597507) (lf 1597507)) (lf 13282196226605860044900) (lf 3342703))) (node (node (node (lf 9887652990688889487364) (lf 1026922976333217803) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 9371981917422762115126) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8560145022098342395936) (lf 14966972619) (lf 14966972619)) (lf 2023655)) (node (node (lf 46732801155093) (lf 981879282806915096) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 1035951066443415624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1558295504352788506) (lf 3293455)) (node (node (lf 10805829787) (lf 837764093523214380) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705567) (lf 134702523645972) (lf 69823216705567) (lf 69823216705567)) (lf 6778806341) (lf 3342661)) (node (node (lf 56628540137507) (lf 8412580087702768582708) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734143692867) (lf 7010501415318493364236) (lf 46734143692867) (lf 46734143692867)) (lf 925797) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 837764092583575563) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 1026919678603984948) (lf 1515687) (lf 1515687)) (node (lf 13893165251) (lf 8191264172823892541452) (lf 13893165251) (lf 13893165251)) (lf 7584211049)) (node (node (lf 1302667) (lf 7516782603) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 8412724206189379584058) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745107) (lf 999900283486847014) (lf 1745107) (lf 1745107)) (lf 1720444884563640382)) (node (node (lf 100066162565266) (lf 1008911876090232856) (lf 100066162565266) (lf 100066162565266)) (node (lf 136901614297269) (lf 1035944470044786772) (lf 136901614297269) (lf 136901614297269)) (lf 15101321435) (lf 3227941)) (node (node (lf 15100813457) (lf 1116987273641525292) (lf 15100813457) (lf 15100813457)) (node (lf 7084410014100092207262) (lf 1103509463866605616) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 108203214782563847118798918) (lf 3391829))) (node (node (node (lf 4630683653) (lf 819754091852234763) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 8412580088802280210486) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 6494019608349008805910) (lf 14698504387) (lf 14698504387)) (lf 2007267)) (node (node (lf 11879456909) (lf 119856096477274) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8265123235300205346880) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 891817192172601406) (lf 14295916693) (lf 14295916693)) (lf 17249067201)) (node (node (lf 120409073901723) (lf 1117018059967332376) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276715) (lf 1117012562409291866) (lf 105015911276715) (lf 105015911276715)) (lf 193520556818464) (lf 3391797)) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744817) (lf 6124985642184786214924) (lf 141300197744817) (lf 141300197744817)) (lf 9076870067985174806694) (lf 3440993))) (node (node (node (lf 1138699) (lf 954863182198259723) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 8486484158687564480566) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 936849887898239002) (lf 7449747535) (lf 7449747535)) (lf 8121147495)) (node (node (lf 12013707411) (lf 1117019159478976523) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 1144019866925006912) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568218308758) (lf 8560181067388035842110) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3547567)) (node (node (lf 103364831641740) (lf 6863008545114027376684) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685058221) (lf 1117019159479058534) (lf 12685058221) (lf 12685058221)) (lf 15504023779) (lf 3326271)) (node (node (lf 125906229436579) (lf 8412535051706494795828) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033746499) (lf 6051225687487578062860) (lf 5033746499) (lf 5033746499)) (lf 15638257893) (lf 3424627))) (node (node (node (lf 11611021453) (lf 1144016568389681163) (lf 11611021453) (lf 11611021453)) (node (lf 7449600047) (lf 864793387868880954) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 7453250307880231714852) (lf 1712209) (lf 1712209)) (lf 206716307161192)) (node (node (lf 10182981059645083369476) (lf 1144008871808172056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 1117018059967332424) (lf 101717107957927) (lf 101717107957927)) (lf 120410684874907) (lf 3211543)) (node (node (lf 10671579287) (lf 8412553061706957799468) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405495) (lf 134702523662358) (lf 106115691405495) (lf 106115691405495)) (lf 57731139018789) (lf 3260743)) (node (node (lf 10847144912193109417990) (lf 981883680853655604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953940565910645915652) (lf 828753600296828940) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 69826572574823) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 981879282806915083) (lf 1204363) (lf 1204363)) (node (lf 15637815461) (lf 9150620987438333214772) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453701) (lf 6272631656766815633428) (lf 44535120453701) (lf 44535120453701)) (lf 62129856913457)) (node (node (lf 1695903) (lf 1026937272601968724) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9371972912422530613306) (lf 11879702701) (lf 11879702701)) (node (lf 1794259) (lf 828759099868315690) (lf 1794259) (lf 1794259)) (lf 141304358953151)) (node (node (lf 153933775577108) (lf 125351037042712) (lf 153933775577108) (lf 153933775577108)) (node (lf 12953526453) (lf 9372062998708729348180) (lf 12953526453) (lf 12953526453)) (lf 17114603743) (lf 3260711)) (node (node (lf 1335331) (lf 8412670155297269645356) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 134704134553680) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 128108608643271) (lf 3359067))) (node (node (node (lf 1351813) (lf 954862082686615563) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 1026920777310076982) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 6272613645666841002010) (lf 14698504387) (lf 14698504387)) (lf 2023635)) (node (node (lf 1712273) (lf 1035951066443415563) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 9371927879724791709760) (lf 12550840499) (lf 12550840499)) (node (lf 1827027) (lf 936856486981271620) (lf 1827027) (lf 1827027)) (lf 1157564758855778496)) (node (node (lf 10805797005) (lf 139646433361944) (lf 10805797005) (lf 10805797005)) (node (lf 855787295844221098) (lf 9150612004428334268512) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101321377) (lf 3522869)) (node (node (lf 29140078338083) (lf 9150611975841031946284) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695649) (lf 7010429357724455305228) (lf 141300197695649) (lf 141300197695649)) (lf 57731273498697) (lf 3391845))) (node (node (node (lf 614411) (lf 1035927976698888203) (lf 614411) (lf 614411)) (node (lf 846773498580123788) (lf 1008906379606097974) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449731143) (lf 8560199061995336056858) (lf 7449731143) (lf 7449731143)) (lf 7986798647)) (node (node (lf 14161207443) (lf 136348770959472) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 116555749425224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 8191264204709729747014) (lf 16711950549) (lf 16711950549)) (lf 3244301)) (node (node (lf 4228128799) (lf 8043600165833586163756) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1103472078054785036) (lf 35738356244535) (lf 35738356244535)) (lf 1892579) (lf 3440961)) (node (node (lf 12148056197) (lf 7084387492795500675124) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 7010456379322219577356) (lf 14161584323) (lf 14161584323)) (lf 16040878283) (lf 3408249))) (node (node (node (lf 1417357) (lf 1026926274868150283) (lf 1417357) (lf 1417357)) (node (lf 16040468655) (lf 9150449853951027707962) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 882806693040783396) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16712130793)) (node (node (lf 12147925125) (lf 837769590141796376) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 1144040757645852744) (lf 135802102669463) (lf 135802102669463)) (lf 120410617757850) (lf 3408153)) (node (node (lf 14966579351) (lf 864785691287486508) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372719) (lf 1103475378200330276) (lf 106115691372719) (lf 106115691372719)) (lf 125909316706469) (lf 3457353)) (node (node (lf 15503515811) (lf 1116991671688036404) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 7453250294686092181516) (lf 125908377182403) (lf 125908377182403)) (lf 69826438291535) (lf 102258473893899))))))
set_option maxRecDepth 524288 in
private def p27525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16403847818fc61f5a3bec7e30ef91d163f187448d8b1f6c36247178fb61c5a37ac7db0de91b9e3f586e68d831fac36047658fd61e023b1c7650ec51d4e3b287528e7f1d9439f47038eca1c0a231c7bb08c51ee63dd87b88f4b1eec3d2479b8f761e6a3e2c7d10f891dfe3e8877e8f831f443e046cf8fe61b3a3e1c7f30f851d663ac87ce8f8f1d643e447b18eb21ec23c9c7590f251dbe3ac876e8f5f1ebc3e647ad8f5e1f1a3c4c7cb0f591c463e587108d871fb436147698fda1da238ac7ed0e2918ce3ec86328d9f1f4c31944638f12118a00ac6cf00291b2636480148d8b1b1400a46c38d860052360c6c10029363e0288d8e82b7056c7044d3780ca34da696c64b1a59341e05f8d068b0719342c142e38ca20b8a122c065048933ee0328cfa8b1319342c445858c9a16122c3c64d0b0d12f632784bc85c3194417042e58ca20b9216fc65105bd1a1e32586869a3f194468f4e118082345a707c6b50d1d38361448dbe8e4b1c9411a4e0b82e21c7a704c05b0196049a703c5650055381635f868e9c0705c408b429784d602b41d28296807700ec05980549c03030c2454dff8a5e1d5624f84fe87971ebc3aa43c387961a2c1e147878eb21e1a390c0590152094c018806a8d97005436587209bf7018c0bd8dfa9a0705c405146ed8082340a0f9c05103e50236376808c83ef014417481f69bfb031423380a29bf7031423480a280df36a40374df98546028a6fbc621090110c61eb843083ef07dc0464d8f84de363a6fac7730f071fb43c14df384f6028a6f8c78b09011bc6378808c9bdf1a4c1ba4d9189761382687c5331a1d1b9e373808c8fdf36440f947d58fde1f54319429d874a0a72399c533090907de39981f69bdb1be43834d97802a02346cb86c28e571ebc3954deb8142122a3b5c7db0ed537a60d5825e9b5336a404646e98dd20232687c08d090a343c3734de79bb20eb2119c3290465379602e82329bc70d8c1d34de18fea1d363f7874c9bbf1e4c3ac86e49bbb1cac3d786e29bb7195428387489bb31f843af46d18da21e4a365c7af0d9536262478d888dab1b543cd4dd79a5e14da6eac6550cf1356e3fa87a18fde1e823a5cd5b0e951f863f187e08ddf1bbc04647978fde1e5a6e9c11905ad349e15982d68e4b1c9469382969ba30e9c6b3cd670e95373e6bc82d49b9b0acc16a4dcb82f20e826e4c7e919d9371e32a8dc58e7e1d943f4867a9b870adc1b5832c8fe31fcc3f88d7c9b830acc196874b0fe61f7433c4dbf88d6028a6ddc2b31b751c9e11a808d1b2e1c9a6dec7eb0e491c763ed871c9b33013c0468d99022136ee16a8d4f065936e63f9874a9b6f0b546dacd790cf11cbe393872f053536ce01e8d169af735ec33c46dd8fda1b726c6cd8d0535369602e8051034a369411a8db18e361fb439347338e661c726d7c199079936b60288da49b57056c046806d1b531b9c3f586da9b4f02a4129829a8da3023436886f08dd71bac04647758fb61dd26d2c1a503e5368e06185450339368603582971b3f1b74397c7ed0e5d36760338d9b88ca028a37cc7db0df1366637c87338fb61baa366c6cd0e6536560278d948e131f2c38447058fda1c126cbc7ed0dd11c36386818c9b2b033c363c08d0dd61b1c37c810c8e3f034c08b46fb8df61f2c38f46f38fda1bca6c9c6cd0e413646390808d0d9a1bba09dc0630275363e0d281f08277036c09d4d8d811a1cb43f586e69b17024404983a09a6733c433b4cf580c604ea1cdc65519e90e661cd809d07311d2623d85cd1a651b5e36b87489a9f353c3a541b5836606d43244d3d86aa34f26c4c4ad1b0f1e6c33d86d58daa1f9a6c2c6d91abd360e32a8d7d0db31b643f84d8180ea113a6bfc79b05661b5439e82d69afb195434c4d459a8a1d2a6bdc2d71af31f7c39bc7ef0e6d35de3ef867a9ae719446b946d38fc21b4c3af83a68db31b643ee867a9aeb0a2c1d34d73857a0b826b8c0e705ad35be31882d69adb195433d4d6b835e00aa6b4c1890a6d359e36c875a9acb1e642564d638f721b543b083a89ac3123c2754d5f8cba1a626aec1890751356e36c875b075135663ad87418fe61d026abc5351aab1e5c3f787b49aa7062447847398e720ea4369875e9aa31fc46a7c7f30e69353615882d68faf1f5c31947998fc61e626a5c6610d59352607086488e031b543804d478f2a1e7e3f9879e9a8b1fcc3ee4d438da61d141774d418fc61ce269fc075032e054a69ec1951a7701d40a94d398c6e33f269bc283048934d621d84469a6719dc698c5351a5f1f843f187b68b0319342c04d2d8d661a1a695c65d06d20bb20d6c1ad03560d12694c651063e0d4416f471985361c64693c7eb0e5934961a683449a470d4c3474d218cde10722d2c7cb0df5167e20e859f0b4a192268fc34b057e0b7a68ec09b005506be0d681af0c91346e06180549a3311d40514d17817601523d4c7eb0f513456234848a9a2703041564d1188fe1dc63b88d0f8fd61e2a686c27f0c29342e2a4868e9a130f6c20e4d0788ce122a682c4670839340e05f80549a030d6c3474cff8c7233f61aa868e99f706c412247bf8fde1efa67cc6470c7e05dc0bc830a99ef0364071815099eb19e4679c69719e31f74677c7f30fe133b632c867a99d7126c24e802a99d319ec673c62d05a9339615b835f0655338e0d882810411) (q (ReplayFast.packedGroup 6 0x145c74e4ebb8ab2179a42fc35d0d3a236c1a78135068218ec162868f10be1af41b488809d6f1a7446d805b00ba0cc46e1832f0566217c1ae83631092220418983590d7a3a6e0cc83c69ce70d741a044379ce6228407387b701ce10dc73988a11d6e3acc45885350a063a9c3ef874d0f2e12b4318805b00ba3a6a75bceb3093e22c2739c4370d3a236c73984991d2222c43d085071d5f1ed429a4e73886e039c34e88db0caa040c424867b0fbe1f9c39b87b91a4e14d443885030a0e22c425bc13509f510de75788a101ce1a7446d865500b6017c21b86770fbe1f7439b87a119de12dc276869911620d7408188491a4e21c41a7813506820abc16b44b79d5e22843d08e910e6e039c34e88db0a06141c45884fb020604d44248d2710e110de75788a11ce622c475b8503097616e423b8057096e13ec27c80d51122172c462844f086e16040218eb98aba00aa75bc69d11b6195475b867a9ce71a7446d865500b6017c2838e7309d93ade3ee8cef0d2a18744694eb58a0e13b2748c05b00be123424c8e909d5f11dc0738eb311623abc3da879709663ac61f68d349d5f039c75988b11d623aba759c05b00be39b42478d659aca1e8a758c0e71d6221c434e88db0caa35dc02d805d0e9a1e5c256863106613ac629981850d3a236c32a834f026a054c021867b01ce1a7446d865500ae1f7c3ee879719de12b434c848d06ba13fc1a080d7059610dc0154eaf81ce1a7446d805b00ba14dc28185071162127c75387df0e9a1e5c25686311d370cc474d84fa9d4f1a746b688da9d4b0a0c1ce47b78f6a1edc3cb87e1095a18ac33d4e83831214e234ece83118a234c02b805b00be01642f8882900fe1a74458843b1c5e11345f1823b07fa1014099802a8d3b3a0c462869d0ea21e943a78d4100b6017c75284ef1cda18c44508401097a039c0818ea69d5b156403f868b047a17b41308bdb0872079c0ea8eab826200aa753c2d710913a0608084bc9cfb15742ad802a8d3b3a9c34e852711611a767408ea70d3a1a84469868900b6017475285f10bde20a446285590c9217a4157823d1cf93a9e02d805f1d3e22c475588a11cda1e8c3f08ea69d573a7c4588eab0fbe3a9a755cea51d02234c344805700b6017c02e87a109de17c42f786311052231403f83310cd610042ac88710b0e113432482cd0596079c754c43900553a9e74f88b11d4a3a0435988d70d161a24676885f0cda3a9c3248ea910e20e3435885e1067d3aa602d805d066218b433d4ea780b6017415782c51cf93a9674086b5117e234c345805b00be123427787a30f421e643da85f1105201fc750849711413a8e23b85349d4312b425580e707da055c227818508ee14e274fc49f1d3b10ec27c4e9b826a21c274cc49909f13a5e31f84f89d2b19343474e93869a1a3a748c4ef11613a3e6ec83a89d1b065c0c980a29d17040c1714e898c9a3402743c35d07513a1611e85e89d033a044628e838bde234a740c64d0d1e39fe1ad88290be2234a73ec33110e139ee2ac85829cf308f419f4e7785660cc273ac2a5078939ce3d18e718fc219ea737c2b706d60cca736c48f09dd372e141833b1b9539ae33586b09cd301443bc87751b261bac00581f29ccf1b743b94e658abe179a731c0db1c0539862928e5f893e13e272ec0950abe388272dc177022d396624f851709f11cbe055803300d50fc612481a30e5d03de37a87170d8a0fc407b4e1d82e60672703c14b0d1d33862348e1c99bf159c7034cdd99be115422e8cdc99bf33842298cde8b57169c2d586489caf19443474e5584fa0ab2729c3e707ca1922728c35905bd0f0601e805487770f041dd868e9c9f0af416f4e4d88aa1b9a725c17d0145392633586b50a3e1aba723c27f055939162ac85809c830e741cf834f1c81390e35b86ac9c830b141a24e3f86f6028a71ec1811a311f6e0d182350fb6072271dc0bd00a938e62af85ec9c6f0f442074e358eb21c8a706c17d1c1938ce3f784089c5707cc0098410860b11d47154303860a0c0c3244e3184d2163c30f86029a330a2468c4e2f8ab217b21f8c3f1039538b62af85b49c571aa47104da1849e3682714c2b30655389e16a87370eba0e9a712c10d0b4a1b22711c64b0d1d1c66134858f0c3e1c640f9470d8dce1c326f8c6e71be1388614486149c3f03e40e7802a9c3b14ec2454ded821a37b40944e139c260e5a70dc5ed0ab2159c0f54e19835e07aa684c4731a11385e328864b0649385601f80549c270a243554e0982fa1c7a6e0c5ef11e11cbe133872f046936ae3548289073d36961ed84089b4300c40d1806b1bba08d2392c05d0492068c39247f38ec60ea23f7c3e107be19223f6c2890d460e7a3f5c6b50cd6147c35547e38e821cd23edc7170e511f663dc85348faf09a43e7c0a90062094c3e747d3815209a401881a104a607c438d86dd00d50c3e3398308860f0c1c320830e8fa3059c6ca472584ce1c923e7c0591b4101be02c806e8f9b01443f747cb8cb237023e4c0a71b5508ce02e82328e671154399429d84d60a72218c05f08611eee1378da4824f016c09341f180a207c211ac05d046904a602d81288823014c208406b80b201aa217c05f085d103e029840e882b014c20a441380a6104a0fac05103e907e602881f88223013c088410d809e0432087c04f021d01b602c806c80e3) (ReplayFast.packedGroup 6 0x3fbe064810c9fdb05ac0864feb84aa0722760c34f1d813fa614983ac9fcf0d3c0a84fe5814e01b27f1c5811fc3190c25e4fdf89c23f7624b84bc8a87150c3474fdb8aae16027ecc797095d3f5e3b986d18f0610ba241c6d109051ec637887b10a213f560d081f09fa717dc1b48f009fa31e7439f82d89f9f191c32084d69f9b1b542554fcb834a1f326d6c26f1b593f261188ce48fe31fc46ea4fc78cb236d46a64fc5826a0b141a04dc59b8a349a7e1c5590b0d3f063ef87371a993efe33b86cf0fb93ef63bb87750b4a1bac004810c9f77155c2c14f8f8ca23e3a3e4c05b0f913ee639b82d89f6f11140a74fb5892e3afa7d9c6550d293ec621d85e69f5f01fc2274ddd834237727d6cdd70cf93eae1a7839c9b2b058c6ca4fa98e6e0b527a1cf430cf93e9e3278cfc9a5b19846964f91869e3e427d2c6bb0c9633f2084c10b0212365a7d1c6dd00d93e86333831b1ea53e7e33286869f3b03bc2594e278562389a7cdc1f91f331bec08847d98d321f643fc4f9786d2357c7cac3a71f271d8c3fd48bf86b622fa7c8c13502a13e3e1ac868e9f1b0df41a483c89d633ac416f4f8b8aae16d26eec2690f991c2e0d0827503e513ce3b58784865311cc20e4233813e02540ce41278cda1ab2002c4f319e9000e194824b000a049c001800f1bb9001638587090e561b84119800500d537be0b682771bdd37761338ddc9f13058c06781109f0f013c0b586ee9f0b12841f48648886710cc7304ded82c6033c08c8dec9f0706247c0ce8f0cf93dde72487eb0512147c35a86570cb23ddc1ca8f7d11aa3dfe3068f7b81463a347bd4f7d8c0e1faa0cdc19b1ef712242a54f7986b6054c0ab80d519e93dde3038a6a9cb33cdc28f87eb1cb23ddc3038f689eef1fac2388e49051212247254f759d1a152a46bc34911ad3dce1a4868e9ee319a43554f6f8cae19da7b6c4971ed719cc3244d238d7a348a795c62b0c5a3caa78cc66d07063c627b4c49f09f23b2c26b4f6782e63b827b2c3231ea53d8e21d844c9ec310d42254f5f858603f41714f5d8a0e13a27adc35b00fe097a7acc07508953d5e1b483a89c73019c0328e389eab198c7a9c6bb0d0d3d460ec82e49e9f3cd47884f4d8be6233a7a5c25317f9388e35d8e229e93019c03184fc9e23026c047806700c23c4279fc06700ca38bc0308023002e3cfa319c6330f3612aa7a3c6b70d1d3d1603380651c5d3d0e3ef87371a4d3d060778f3c9e7f10242264f3d9b8a0b5a79ac35500c2018c79a4f2380ce005c03280211e453cee1b5839a9e731f7c39b8dcc9e6f019c031851b09f93cd60cc81529e67123c2564f3180ce018c78f43bf86aa018400f801700c60c7c79283bf02aa041c797c64f0d1d3cb624780ef1e5712b4794c2d71e4f1cfc3ce4f2580c2018c0a94f239c5e07aa790c06100ca097a78fc49909fd3c761aa8f1b80c201941304f198d6e1aba2cec59d0c913c5e1ab81d904c13c5632c8f149a87350c3fb4f139e260bba78ac2ef0cf63c4e36b87e8909319444244f118916112a787c50709d53c362fa85ea9e171b542564f09836e06e43244f078f421ed429b4f0580a206843604f0380be116c3734f018cb61a5a77fc0c11dfb05cc0514efb81823be60ba80a29def06ac1224ef58b96171c57d4ef38b8217142de8af48fe31fc43ee4ef1893e12da777c04d1c653bb677080a300c60d12775ce8f19d93ba61a7868e85e711cc35542eb85d618b41794ee7898a0f9c35585a708393b9626285b09bbb092c6ee4de58092041a6eec06b1bba3792771c6b90d1d3b86032828301453b7e0708cf48d8f013c3634edd809a00aa76dc6b50d553b662b086710c913b5e154835300ee097a76ac2670346092411a4ed388be16342084ed19b3e0a6a765c46d1d953b3615e835905c139fe0bc833b05060e5a6c2c33b1a6d236e6a0875e91af0ddc162833e91a70dac6c248bf80fe055a458c53711231ee43fc48818f321fda438c1d905bd202e32a8d888d3b127c27d4437901622c421b88bf0d3a236c283805f00b63ad43d087b50a6a234c4484437886e137446b480b886e235c73f864b0d1e1aec44086b9117e1a7446d805b00ba3b344388363065e1d343ae83a90312202a766c1351d993b3e141839e9d9b1a7402d805f00ba10ec27f84fd189a190c2f3828508ea1852765c3e308393b2603f82629d6319142c348d388f6234a753c5070a6d3a4621d8e58918b0afc1a2443791a610dc2f788c491431e5c2554437886e1a7446d8ea70fbe1f743cb87a119de3b244588e9111421564756843b091a38bc2f382850c2a11ac75884aa9d93016c02f8e6d09de22842468ebe9d8f126425e4ec586c60cba761c54702a13b0615f82e29d5b19542ac843b09f23ab42f34e919d223afe20084bc9d6f19cc26b4eb38ce60c2a756c5f50a061a5242fc2b106d20bba424c3510d1d12c62008586886f039c21b88bf10be22c47598849096221c475b88298e9e350469344b180ae016c02c805d069e12c4450864f0d1e234c2f885ef10523ab446244b18d3a236c32a805b00be39b424787a31a821f843cc82d90cf212c40de85b90aea0fb42c488c49d67217c45880e702063acc4504ebd847a349242fc437117e039c34e88db0caa3af42468499114212b43ca879b19de36e43f386771d6e21c442f86970c2e234a75ec437117e))) (q (q (ReplayFast.packedGroup 6 0x3b662508ed8a31b14ac3554d778cb235da8c5c07b02ad462615880ef05ad461e0908150916322c434c4f5586463d528c2d03d1aa2433a8c1cd5d2303236c16b517f8d6633ec23a90449e3f04d478f517d82a2054c0218106a2f703bc823517985623cb28bbc0ef1e5133ce679867a9dcb155c7725175831223ba8b9c6690d5945c625090bea2df19640738d88a2db12843244e718a0e195473887a30fee3c3c6be812106ba40828b5cd57200145a602381549d9f0d147678340a2cf176c7b2516586ba3c028b1c7e50f8a16628b0c4770a0614d2888c1212221457e0778f32a2bb1b043b383f4a2b7140c357515985620bba8abc1890759455632c8d87200134c6698867a9e1f123c78751538a4e3bc28a8c3fd0b0d453e32c86571495414603d9050a29b197434b514b85621964176514980c644ea8a3d135067d45160618d8094df195432c865714dd450e2ae81d10b0d4506237847121a144fe1a780b5068244f60b98150a2770d041a18065226944e60318065068544de24b90be9e4b023c04b819d1e4944d616582cd005544ce031806102a944c62ae81baa25f0df41e340b582a2055405a819ca25b1134895c0b9091544a61f5802aa24f1adc1be86aea24b195479e51238c9a0b2c2ae8648a24306541e4511f8ce208142ab85d70b6535c624686311ae1447615782d49f2b3e5434b511b8aae41ea88cc64d1dd1445e84b83691f2935c66b884bca22b048427751138bb21a1a7aac5d91ea944460c28150a21f0b141c68340a21b0b141c6833e9a8f123c6a3510b84aa433a884c5db1a59434635990d09af335e416c510780f6100c227510581ce41da881c2c51ed94406322833e9baf375c33d50ff8aba07442c150fd8472098287dc66f0c9143e624c90f7809a012425e4e739afa048473950f58c960b1433386488da71b4c33c50f39a623752878c2c5068d389e1b48e26a1ab0a2c86a50ef81de12b2876c0ef20ed43ae1f984aaa1d301342044d7785621f546bb50cb840a432a873c0ef1add43963328648a1c718d431b85b09e533ca425950e18f5a1de286fc66706360c223e1c7c30fb93a1e0c28e86a1bb195c4ec4eb98b12160c2028eb89aeb0d746ba50dba19e09541d350d98ce20c3286bc1c51b9f373c67650d5830a0eb2869c31d0d0d434633086aaa19f0ac416a5037869e40da866c349058a0ddc1a050cb8ce240b2864c28b04b53cae2de8f6e9adf3cac6b750c7837a0b52862c38d0cda1aba3f9c7f30ff5430e0ee825aa183195432d8b4c9b9f0ac46e750bf8cd6192285ec66f0b6d41761a9905ca0ef41dc33d50bb81f600aa85cc61b074d35e66bc867ca16f171c2e589fca16b027c1cf4d2f8a6e34bc33b4e8188063a02711c3531c4542ce1af8eeaa1631acc82250af86d23baa856c28302f20e72855cff507593abe3d08eaea153048473b50a7804e007408350a59d4219f2851c02519e9428631884eea0930d6c03f9048a13f08141844ee38c963b8a84ec4a10055379e6f3867aa13703bc6c450998c620b5284bc65d06d21a5a84ac12102a93a863ef87e70f2e1ee475050938d6a3dc2848c6b70d55353e6a78e28a11f0d8c6ea8d451c5142366938d791ba9422e33485b687d30fa41ee8580a11306e40d58582a10f17047b750859aa21a5a841c5f70b820e6a6b7c67b0fbe1cdc3cb8d6ea10306f41f68586a0ff06f483ecdcf0cf941ee2eb8580a0f31f8433e4fdb8baa3f6a824c2a520911a5632d85f70d2941de7dc87dea0eb123c7ae507380560b34838c4a30c91351e7ae8d47095541be25181131d6d41b628387f0a0d7236c1d650699a821e8a833c6350d1d419604e819ca0c714e4697867ca0c339dc6a78dcca0bf0d8c54e505d854a098a82dc5d70b054166026844e9f833f04676479d8f3a1cfc6a65057880a41560f385869e0317dc780505382de028a828c405089d413e3a68ce49b770d8c6dd504d83ba160a825c2a5078541260ee8262a08f3f4425950458cc21aba821c2a704c537866f086969adf35bc256504181623632001c26b00053b9e2658ee691a719744694e1f83be387a68cc0611a313db63278f6c9deb16f477a503f815601b277fc27d1dfd1cce0578732853b02b414e443188b210c2805c17b20153f960178fe4a07b0da46af4dab830236aa72dc0db1cb5409e2ca8436a04b1adc8134d4b857e4092002c17b000933ee3598d4a85030a0467d503ba06a21ba81cc13509f940de09a84fb0c8e0d1281ac05b00ba39da819c47520630a14051502f8332152a772c5d51dc940ae2ed902aa05b0b14184502b864634b2814c37d0d59409e1c18126a04b0d2c19f4e438cd6390a811c6470619408615f834b06810a5e1248296a03f11d40c086a90a5d407635a86aea03717242e185cd1699135633984d5061940662dd85c90b8e2bf280bcaf71de62bca002c0e3000934660598d18a02b068413981f0a027126427d50118ac600aa699c6551a661a52807c5a3065113de07184f719e9403601c84250aee0fd2805c46f09ea14ba804c5650872179a803c23d04b503de01b80f6a00b010402a50038a9e3efe2de8fbe8c7318e431a84d6a003123c2554fff8f6a14e2450c48f11411b6636c86949ffb1c6c0f84ffb8da619f27fcc15d015a1b1a7fbc26d0dcd3f3633e848f1f993fd63dc87609fe70f5c2174ff182ba) (ReplayFast.packedGroup 6 0x4322969c42d1cc94b463278d00a59f1adc1a983831ce94b3630385b0a597181c8124ee59dca4342920d24100553bee23a8efaa1a7199c86952c98cd614b435752c7864a08ba909c17b24254b1633486070b65063e299818ea5870d3c1a282db059a041a960c3a504d61f3a95fc0290042006c1a791469f67141c7d944f387a610bc27983f4a57b0dac15b832aa5770c5472752b980ca0a1492951d98c7e4762734c5911cd14ade0af80af0de13746672835f1ba14ad635b924f0d5d3e4e7c98f569c5b38b430a410d819e0432094c0cf02514ace1aa8152a5633c2412252af9e1234da956c9970be22c02955c5f10bde2642954c2b706594a9e4a88d2712f12f6e02e805b17b51c965dd8bb50e4a2ee2952c029004e0b3c3f7527ba4f617aa951c11917794a8605d817103394a7e2ab85d50b054a7605a817102a14a6e01e8106a53302ec0ce52978b1e1c2c39187c70ba139a67348411001a004c3e6529588c2115c29a42f1809e014417852938df23fba948c51b09f535de2ba8dce8adb35dc2b68dcea51f06f46e7528d88a212023d5c561083216d2382c1031d99144628881290e0a1eaa945c5f70b823cea944c48b086a1132940c35125014a1e1529006a0b7156482d5285887e13e2941cf550646176c7d08ce3045d35ce1898d72a5030c4c727527f809a480a6fbc5271cbd1f8e32e87e29b3716542c78cc29a8719746a18d5e818705bc03180c31b351b260588df680730f4c01c86c8a4fb11641eb840ea4f709140dc85e6a4f305ac08852778ab217a293ad26b0eb93e9e35b8fa6a2b70d748ad52738abe3a12938c0b1075949be1a78340a4db10b42f3526b8e9a499a934c43b09fd12b606880c90959499e159832ca4cb17d436c526382320ea2930c6450c7a0c3292fc2b30d9d3c2e7858676a4bb0adc1af82ec9cf30d3473c525b9d0a08f488046cb83421b2c80a4ff182323fc2897c6b7225d33762818cdca4b301fc226502f8d7a40ba68cc1811a31401e1a69006a08b1acc82252078696481a084c04f02111f4602d87d09f7b013c7de4ee58cc63b926cac05b1b29495e01f8d6aa0d741ac69342a985520a84051524d8d6a4932822c6610d560a24822525586b63b8a438c35710e1184e33486130d59494e0618dbe9d1f3a3c33c5251878a3bee13f8efaa49f0e1c1c280a2a49b146c2a5512f869244ba8c0d18123fd492e2838d5ea493011c025814ea48f17a414085b6a48b0184033844ca487044c1865241a3d247ba8e7c06300c2023c04b91cea47f10042c05149869e018c0328097013239048a4523d8ab60ffc2c040038152000a91dc55d03a207f416381baa47307f40dd45ad8b5a192291bc3550332055a47fc36311fd398627c84ff1cc205ec05151f9a26a47e28e8c40723a148d624c849d19e948ce7528173246305e40a951f9a3f200aa917c09320c948b60b78cf4a457055c0a980d51bc948a6025810695b30b2467a4a7594ea2b62913c173029d489601581312275488e09880e4a2db19cc8b652218a0e39ca842c363210a373217fc2ff0c9132a66428c11049e32a290fc49909fe051425e521d84920e9a90dc2491c5141c63379070a433018c015521780c601941a24f4b8d16055a63acc9f1e9631d2851d0a30489480e0339202a42b14bc805921383020d024abc36906c6255a908d1e91ed5483e1af89dc9a1b04cc6864f6b893e3daa906cdff09f909e613c827f0bd1482e1ae839aa41301342c0503f806640fa903c2bf05c148160bc8cf4a4070f7401547578c0a1d643ab4cdd88b633724efc55913bd1ce639c82d4a4031d343ea84e506592a96095815102e2039242fc65d10bd29d6552835f14e947fe1b183a8a3fb0af47b547e3a19e1f8c42f51fb825e13ea8fcc0fb026244fa789c6551e2635b251dc67123d21922518ca311475289e1b18a26a3ef0f6c8f551f5861a037c32451f3812602441ce51f1897e131c0d751ef8ce641c28f6c0f9005547ae16082c3005547461ac83ff23a147a616391e8899f133c261864893bf277c2f451e9859200aa679c65519e51b6632a86d8a3cf18ac25551d18206478a53fd1d1016928ee53f836b1475479609984fea3c73d7c17182c10055478607786571b11477e33984a30592192288ec737223947762818d32a3b701fc22551d98c8e0c226f0c3631bc20cba53cc3630655244e1af8912946b29e41b58a3494630da41b18a30a3af045475b51d58e8a1fda8e9c0d701b219226a4cd4902a947460ba81509a9f37341b18d4ea39f06740a751cd9e7237528e5c0d502a5277e2ac85ed08e207744ef51c986c63c028e3c07302a5471674680a300e63de2686c4a709f5277e1ad858304b6175c68649d193a20dac4ef51c3847a47061ad807f03ba098271fc3791c7d469e11485b4803f007c8d351bf8cde16ca8dec6550cb229ca8ddc13509fd46e60498091073d46de0fe830ca36b0d3c70749ff944617244ff51b39c2a08ba8d8c5bf16ad46be5378676a35b09f41cf51aba3220b7a8d4c369074d469e00b8107226546961be8e48a347145c77851a19f261a5a8cfc34f072204b41a0519d869e3b8a8cdc489090e028a808c66f0c9215848085199826a0d02739c7df0fba1e846778e7309d5465e2f78b06a32b0d3c09a8ef10a523b3a8c9c79f09d946460e781df0055463e158865d0f01)) (q (ReplayFast.packedGroup 6 0x7de3bb8bc7001e2ecc0fb8bbf03022f2429985cf1b322ec40fa8bb702b2024470a8055176a01040d08bc10f9a09d45e68ed31cc507de6cc841317861c8c0fa8bb70eee2f1c2e78bb102b209cc0fb4bb18eee2f1c2e781f5176e016c0438bb102ee05e45d78009177d173e05785ce9b33162c6cc4ed383ea2edc13785e31771398e3bb8bc7178a0f4c23f86d10f1936662098bc3013e024420e8d95803a0152385c05f0e162ee2209c1f5176e01443bb8bc708262ebc0b88bb3015e114c0bb8bb100b605640be8bbf04e61bac3ba809100aa01045e08bbb883e38da209c777178e003c5d980af08a607d45db805102b236645df81791762016c5dd8ed31b2a1bac3ba84130846398c5e54ed383ea2edc134933a977707d45dd8bb69cc708b49514d998eee2f1c0078bb308a602bc0fa8bb704e600245ddc5911da51dde3bb933a8f8f0ba480a4777812207d45db826918662f2c37680551c2a4c4c2c4801d005a2ed40d0877703e61c6c38a81c904922ee422685e30bca2f348df861f16951dde2c585911a0a2f0a391c4cd175d1c2e2f18bc48ba302b42e7c00f1765169699e8bca8a7f13345e1441188a20f4c21741f997820f442e8400f801e07d610b8bbc801f30cc5e580bb176e173c708800f1786366468b8e15177200740168bb526260694385400f8a7e2f247088bc10b9e2edc6198bcb0b7602ec2c8842107a2117420887790eea364c3c78dad17720a140078baf02e2340c9298471178e2f148708bbb016218a4946400f976e30cc5e585911c222f0421083d10a7e2f2422e84110ef2364c6d68bb90eee16942e7800f05d22ef45df8221044e05cc5da81f91775003e0fa800f24f11c2e194858b1b5a1c6c38a8bbd0392089c98a45cf9c222f347cd8bc118662f2c5db858f260a2ed49898e630e1610943918bc70f8e15142e786751fbd3e6e6198bcb0c3e4cea731cbb526264a5a6ccc473017601947b38285177e028c681827302de2ebc5d882e91f121bf46c98fd5267d07e6142806501764ae45e38e63014505a62628bc8801305a402782e900121bac6cc871d001e07e2004c00900163e6a687c4551a1d4d06310829aa67f4cdc5da4edd82be09ac37347698fde3b7229fce11178214fc2628bc3017634545e38e15176a1da4769cc331795398e0d0826908a6014c058809508ea11c45e48bc500be398c5d981610a661b9c3c58ed3083e40145e04ed388a611fa731c05f08a6014c769927d0ef21dd46c986eb03e205ac0b382e7175e398c5d84a9f953e16543bc8d930e154cf61158bba8ed30f447698453081e0f443b9876920194cee5dd90e1844e2ef2242c0b10c521212769c41f1c222f0222fc45f082517462c68bc12626108476990e10ba13f2e02e8fcaa67309243dd505f8c3e163c13493390016417a99cc26900a21bbc3d78602a66f08845de505f8c0638d671a81f298c713245e44c33845a2ef254fc59507a2117c20a45a18a7e135a2cec5a10b3929d61ad807302ad262e2998c6292fb125c9284959a0be2b32489c91312b217cc4b6ca69159e0d7c54f49598be6255e4ab8a3706d629ea4abc36906c628b248ec4cb09821922489c91312b225b41b5898a9227255c4b5835f12f9242e47f8913123923fe47f890a946328c453a4bd399da29a2480c34d12012f3e5e7824f04922f4a5e7cbcf049630ca1f8c0ad07e14cd61e88ed29bbf377c24053338a8a1382008c6c71f7a004420749019a4a05e419f48ff91fe24026b2c48f1aca13a2998c52f241a028a55ac0bf0781289e1b48a26951f2944547835f156942ae0c490ab0a6d0cd619a91f291032204800532f892e43ea995c10326554cb63b18de2a6570d64899532983c2416a1a3c06700ca018c1a3864709fd35166768d4519c93c5e03080651e2d4c9e030806325654c9620092449f273e4c81e520d8136025c033806324194c8e3458f249843093c1258c20a6430d2490b4f4d9e9a20ca46fc8df263f17bc7a288cea3030acc8c0531d80ca018c1628d24a637026404782ac8b773d142dd53198132025c7a78396a62f023c00b8054a62b09245dd5313976a15dc5e050f180ca018c1c690f0a62338e404c809b0c2a019c03285eaa59b019c03285ec91ab12ec20448c780ca018c462c3490685224e0328063069623122dfc6690abe4b322ddce39112616fc44785bb113116fe2df85c31195224e46388930b922352987cecb1a0a112a986c029004e0b3a7f0c4011fc212c212bc34d04ae09f41a28179014544ee0158139227541562039054a61715740ea84b0a3430d8c8d091fea6130d8c93a91fea60f0a242f4530581763852981c5031d394c062db85dca5ff16f449d52fd81923fb27d4c7bf1f5218bc2bd4df39be616ca087c0c9021d069e0d081a705a936d632c8db5219d4bee09a90cca5f324e42f7893ea5ef17bc49e52f5972e2e245b487d3171d4bce2f788fca5e309a40f952ef95be17bc56d52ed82d23fba585cb0d0bde2c2a975c0c104c54ba631d868d0132485c1cb52e78cb23a3a6d2c0411b494b9657b92e38bde2c02970c5cb0b9a2c4296fcadb0b8e2b7a96ec5ef16994b6e58885bd162d4b6605b8156862319c418852518652135a8bfc55f0bd144be1be917f216233ec1a486b7225d39d61918e74a25f494489752d78abe4b5630385e8a1930d7c67283a70462) (ReplayFast.packedGroup 6 0x3b4619d80910126481485180d514e90ede0bc8ee0875f0ebc1db868e80d702a4768806aa24f108499a50238c7e408a87ed1ff1bb235b2879c53509d211dc2168446a1c313fc0a3844aa1bf100491e85810c86157425e8e812175430e3a282eca13f153c2aa915c9dab0c6435b8ed49a5f140c697509d8a0e1f62103c2070375417e2478f3309d6406e0739186a0334cb43f4458583a2161280bc353054a430a80ac46b09153f2e38d86dd0e413ef621d85ed0bd6190c35084f89f57398421e80a30a5247ea7d0c6071cc93e6e2f685e7050a18525e7c4bb18611c9e02e872691ab012c46a406980d22f3c5e84f078aae43ea781c0c10339394e9868e529dfb090c0dd4ef9899242c2727c3171c9d3bd62ed8e7a9dab30dc3574d599ab20bb2769c37d186e449a74dc2b70fa93a2e2938e9e9cbb15c43ea4e4b8f12190c9344e41809e0472269cf391ad90c06180864f0ca20a240c086a91d16134c1aa815701aa018c720900b24521132720c64d0c9e19448cd8b059862113a180c28903021aa474584d306020e8409a8e13203d13562e485c716090c0614481810d523a2c269835502ae03541bb92051c82018c33984d5060a39747b583010f5600f490844d5851206043548e8b09a60d540ab80d506ee481427a80051c82018c1828e5d0b4616748fe82c709aa36ae9148f6289ab040425d912889a70c1414481810d523a2c1ce8135203e36ac1a78157067604c416280630abe3db42f6919b089e012c90182070376392c33982c50d520a2423a830d09aa38b426981070ca21672745c15325663eaa720c6a903020a2423a8e3d1dc2018c9598e409cd311e428490f28c2318443554db78b7a195c6db4c378d6e0f1c1e28efb0d5930c602590a7081101a60348bcf1862094c61b4e6380d2092c63a4e4d804a00a475c84089c970b746f24e2ba3ce19ea709c6bd1ee536fe33486ae9b7b384c3574d9986be0dac5574d9382a6010c0a84d73809201140aa4d5181b24272687c5071e0e13aa14bc2972036343c2e585c51695343e80d8b510ad2406c8d84ca180520914142900898fb0cec00245859cfa161263cc23d069a09825e2c0ff17890c2e18c830a98c7433c6a8909698670d5c8f582e2980f100c25e4bf386a24a040248d72966b0d6c0a848b3966a22cc3f54b359166195459a8bcd965e17bc59c45b18ac210642d84b358caa196452d8657223e2cd2459c65511662c9c32a8b39179a28343168bf3126219f43ef873705ae03bc26c8b0897e719542e68aea979b196432a8a5b057a194445e8657166a194c30586090abe45b48f78bcd040a4644184830d2502347c8f98e4a979b196432a831514b52f2e1ab81d925752f160f28ec094af0d3c19f48b38cae1964303860f0c1a2cc452b8b230a3e1ad472490c5072a22cc2f891c513552b66033846f1df112162428c0717e6092460047cf84ee1f3a187c30f1d662f1456c430f861e3e840338bc3060e03541aa8bbf027a0f1c34486b7201619cc75b81b507c600ac08084e0979324ac5e3c5ef125d2f165df830f1f4205bc1aa83c717863d2c22284bd09c12f060bd8cf495b30b1456c430f860e0c3c16282c9178233d25e1c63f0c8e0c2a5e0c16f042a0f0a5dfc6bd06aa3a6a187cbc106aa2efc5de830f042a0f1435e85591eda13825e0c671213d2efe2ee8bbd8d763e8486f821507892ee62b2916c976f09bc7e54bb586b23a2a5d9c43f0bcd2ec60568d8c975f17bc52e490d968217bc5a4490b847a17b247fc02b0ace090c3c4c43b0bd91dde0e990fc8e4b00ac675872387f612f238ec07b0806113238cc34f1e5d1c2e322863d061117460ee905a8b9f0a2477e453f91fe242c1b4836b1219144e06482e90d950f261aa83c8890b1214650824f18f91216129824b18f1119e0bc9226879f02bc726429d86a235ca14bd0171dea406458041f98c2a11c42f641f780c20d3c03d922483eb10d473241f38a66144a0b4cdbd1da9003e99d933718662f2c14b8bcd0b7605a45e380bf03ee07e423380a3176a07d46198bcb0c3e09942e8800f1766163c0d081f30e321c74124873117720a741418bbe852f30cc5e585bb02d22f1c05f81f703f2119c05185d10516003c5d9828505122efc1d293370e4907e60b48bc7017e30cc5e585bb001e2ecc0fb8bc3079e07e45e6846b01460a1c1428289176e2ee45df8dad0e3a1cc414b933e83f32f0c0b48bc718662f2c30f93370dda07e21e7c0bf18662f2c2dd81f70b2216345db8bcd050e36fa0b4c1f518662f2c0b48baf0b9e14fc134845308461644242878f0eea1c74715416984d217446198bcb001e2ecc0ae81691786114c2118e6882d3003c5d9815d18662f2c2e88169177a417c1108bcd079e2ed20b4c45502d1173e0078bb30a66318a2d6c3db201d104e062841283eb07d45db41f185d207c228ac08d0f1214522d4c6a70c9116962d485ac85ff058468740df8592037c17f43cf84d2003c5d980ad08e6057402885a50b16107476584c5079e0f6c5e28bc917823c0c1168767201a2f2a2d2c269015a05740d081f31b2613145e484551f0e3f2c385441384fe36fa207cfbd081d07de39181f70eee2f1c2e78413178607d45db8159013e024422a8e1500aa2ed400e8041083a2f042c58425176237742d241f78eee2f1c0fb84550e472f2420984c51785)))) (q (q (q (ReplayFast.packedGroup 6 0x39241c8838f0d6a147c86287eb1dd246c47bf4ea180fe08f4750910d19da290a83cd2ab00fe3a8411e8ced221a28fa827c51b1d3940962f889969d2f3a5c76d46338d663e3a2b9c07f117e3ebc92c80c302a915ae2b585730c653efe2dc83f5052d0ae674582b89c9704841188e4a911719b44454f0b8bde2b7a76ac35f0cb20acc6bd87cb0da64b9c07381210526061459a89909d3740041f690f2955b0d6c03f925902aa10b488a48a18abe491a446c2310bd10ae615c876d0625165e2cb8af48edb1acc3258d0086270c4c2fcc5ef0b2f17cc4ca4313a5562bd215cd2ef05720c4c972872b0bf2171c2cb89ff0eda2b9a2fcc5f915c5222e1c18ed48e572a042e38a8486271cac97182b90e564dec18985ef15ce27f43b6d29712450c4e9bd83510bde2b9c44c83131486196424786770fbe1e5c74d856f20011cae15c8ae315ee17e62cb89f90bf228fc812860715e6478448f45f993f2196484d891e8b2f1adc7c742b985724bba2aac07f04c10ae615c937905724dec2f78b01155615542dc82970ae6461c1029155148515562f78b010be62654247855514862f2c4fe82b30cfa41f43ef8579114115567df865915f619e4303917f0fbe08c482744f39486171c52242bb9556171c55642b995c62a0457b8aa7270628fc15c8af3057616e41fac205230d0aee7d0842d091e0aec28184e920f21e8a15dc6070cda424c3588aed06ba3e0c48f42b995c62a049c18a3f0cda2bd457b848f111a222c779865705763c2c33b80e70fbe4aac2f887970f420ae480085f9006e13cc27484ef0a060484355868b065b01fc0aa42bb95ee2a04571888d111617d42f882b98cae123c78586770fbe1f943a687970f8a400401b82b90c5e15542a983f5213e1db4065872b065a0cc41b0823485731f542cb82bb05720f448ae538395ea2bdc15b835f0be2264467687df0fd21d343b1832b27030e9c118828b1eb54dfe1a883129f7f195c2a782b71f7d0c4e3368312a6fb2a049bdc5ef15094de62f78ae6a6b30d349ac5101847a4404485537784f202dc1564305860a0cec9344dff88ea37fa182c43b0f1217ac2af8304a50b4d2c942802aa6eb146c321863d09f2177c76d48ffa4d204e447f537399be19229b8c60724e53b6e28d8edaa69b073c8c8856526994dbe039933a8d3b19ac34e8e5b1ed13dc63038f70a6db33fc74e4d639ac614e2916d22d02ad47b607f91ec9b5f1af41aa8daea6d703bc6e2536982062ed432384bca6cf193c7075365820612f27e2c34f1f89487670784e08a2f145c7b44ff583b22ed2672c35f243a3392764c35b1d910eae7fa83aaa2e71ad48b953638bde0fd29b0c2bf2331458e2a79162a6bf3ec43218e9ca38f06548e3535d8c8e4d2c9adc243068945a60259168a6b308f475e83430c76191416281810d1e1fb47424ed386920df489c8ed2a247179c2f6828525613b963038ee49fc710047f1455d8c9a448c83941a98aba06a42c15357804e3b3470f92baa0a7018c82940a98152303c0588c04815302a40558cb097db2cb42838b3e881f09245f6401186b6098a006c011001a103a5f1c05900be2f8a52bca5719e94d5604b889307394d4e67584bca6a30dac53e534fa2da49029a6c6492697129c252802aa69315649a3ce651f354d162ed90d2a687242c2388e84a67f2aac5808b0313fa423c542533d8ace08ec2f4533b869a08f412f4f5186ae3d42397cbbb1cce1cba819c06520654cde048809f0915458669a91611d394cd61a4833e99e333b467890969b3733346cd8c98a65f26fc2f789c898433084007532d87324c5689a8ece9f1b190c2f34efb8d5a3bec3574df5818a122a218c4311bea49f261bc6b71f190c4e78c8383062630da766c3151d994c4e323849b093a46445da47f38fe63c02974c6410c8a16ca91cc23b0ace48e2967c66d0a364072962c1dd1f85418e09090628377159c0dd4d599ab20ea2793cf271e654a8e2af9120975f2ebc52f474b86be1d2c8fd529781de35fa946caa71b4f17bc5554d9f8e42367c6d352798bde2a32544ca27151149d68f4802b0ace3db2913c42d046238ba79ccf390cf948962f78ab2a42b29242f78a4ca2b71ed43ae81891aba456c29b5063a4ea0ea2775c47b0b9a418a6f6c26f034a08d2387c35f056e33b47758f150fbe1fa408c816101923fc43a687630df2339495483a70e1e01741338ded015a3fe4282818c9bb30ea46ec8dd4a41f044c0724e658c1639928fec1cd03b600aa6bfcd7f1e65273e1b48363139d27a690789e8a3f70d7c95449ffa16e27fa8fac67509c136ee2ac85db209936b62f2864883e306847e581f0850f338c104828724ed25b60de8dba92af255c4b646fba5520cac08686fb1b590bce29582f2a3e70dac6af50fd831243f20f8c27303e14486327932e9ceb0d5489046c986a639d20b2c4570d91000e0b28002a3df031480a4bbb88a62eea459c531116516c633785b09c8f031472351e782e2368a8d8c09725d1465618c92cea30f157c96247ab8cde1eaa6b5c0231ad52f6e02c8bda827705dc09d514988de4852894c34f2449398624f8e60a1470b248fa50038cae400a818d153232935ae00b914883371af40cd43e587b60f9425e44738bce17b42399030977301246b5410d82c6043238fc0650356034c024802b1a6e05f419b8bb90e3d) (ReplayFast.packedGroup 6 0x27e41b58dd50f9642343f887e70242039c28187b902a2404c0c2819915c63a9c57642b78ad600445138ed514ee1f7c3ee87370e9a1d049bd86770cb20adc954832b05de0bb4090826f0df63cec3f884610bde27f455592e70da6374c05687d08df719645008aaf1af617cc97380e71332061459a467794ee1f7c3a68a471486274c92885f1211a499c0c2895b01ce048459a456f95ea0dac574456ba6fa0ccc2b5856f0cee16e414b84d51de62b8451982ba8cef15bc199937d002219dc581836b1baa1fc43ef87dd0a061d3467784d91b862bc4090924b20262b9a33bc5ef0ad515be199937d22e215ae0088af9147e15bc2dc8297146615aa2b7ca3f00222be41b58dd50fe21f7c3ee850309b21d346778aed1b86492c090901315c515b635e819907910cce97292ef26fa0ccc2d88bb71c9615b42b789ff1de60dac15b86550cf63cf478987df0fba03bc3a687410df6452a2b7c6770b6115b61998e4b176e15bc4ff85c715ce123c2b64e4ba2e22ede199937d0b6228fc1b58bb715d22bd25dbc9f9211a03bc48f4ae98c2e33ca199d2e526fa0ccc26a8ef309e60a5c2dc8ae115d228ce18f8a3295d30aec2b54ae186d60adc32a8cf119da42cc3ef87dd0fd2234c0b0874d0e821d8c23092bd05da378c0568bb68ad713cc26a8af5154e33c4676861f20310cce9be856b00220ccc2f78b03148619de6ea87df0e9a370c72592bc86670d640088af915ea17c46ea87df0e9a223c57a8a3f13220adc1b5928b07361fc457985f50a0645fc99e8d0d04624a14199807901fe42522d8c011148a2be22b5c5b10cee0a5c39584d509e615ac18f85b9146719741b582b70cf633cc3ee85f50e820bb40f692e910e20c4a33bd2e50adf00448f086590cee28cc9bd856f06d629122b7cf0b056e196433b87df0e9a0cac1188011148a3cec46985f50ade2b9c945917f15c915be33b87df0f2e40042b79200948b17bc5814a338fbe1e843cb8adb15c6123c799900101ce0fb4556831289e713cc51f45b19466135439582970b7616e40088a270ad629141898f5110e203fc67991eb0bea16c2522c011144e0c4c0ec92968ad72b8457b8a4515d20adc32e848f0ad54a5e67985f51d920844946c55f237d13560088af909aa2c0a53bc6791baa19645234a33862607649728011144e19f494687df0fd20a2c3a687630aaa0e9c1188aaf14664af453b528d9d920c4a928ca47148a37645194d998c12182c0514a8988120f742254a27944e28cc5138d9914ed289e544835f144e291a769c18921650c8e1918ed2a48f125c8084de78c4a379a916c0e5180e00aa8fbc29f054e028a8f0ca3f22e317bc521512f8cd2181c3584f47825a0aa277dc52b01450ae635b83b51df5004600883550572193c7a3438387064c6492746118cd614ac30850aba45a055278fc3551115067667a92b28023004415c819d0b2f1acc38c419d833a165c0ce92aa8f8310ec78f419da51a00441a782b90f822c04491819d13fa44bc578818922e242ac52151719b9e19640de915d1bcd44be1a793669f7f039c86a47c18f8200442f7834f15ee3efc51f90ab847a44327dfc2b119da373c32c8f3d1d431fa40de80e710371d8c86a47c1802217bc15c89f9033b0afc7fa4011833a0044359912f0571067600886b315ea0ae496892aa80233a84008888f1e4a0d6c2f9881a802306743e08010976b1cdc2ba82d4836b10ec7d040119d4206d40ce8fbf0a0617bc2fc8a8515562c044fe892315e201fc159907d215606f41458010836b06740da87c18b720a5c26285be836b0ae498982b9033a3a847df8103097a0fb41ac864f036a42fc5da854d037a15ec3e087e50cfa4b8a7dfc19d1d422bdc553867d0fce1ee457685031ad2247a0daca7f02f6149c76f419d836a3efc0ce50d5917e4354764419d836a19b40ce8ea1057245c48f080fb097617e41ad807f1f5e4cdc6d181531d1633d28f0c4971d02193c39191e90c9217e445f8cdf0abe08cc20e906ea2e32a0457b8af5154e2bb448f89f90cfa062415987e920fa1d8c0de8fe9075a26448aec28b1d9115561ad85549dab2a0457b8af5154e28fc76a89f887cb3d2c6de84670d5d06d615c866b092e0ae432783e501f604040ce915d00563c240da8bb9064a0ae408092d70bba08be71d822ea2bb193c89ed30d1efd0f960ce83250572193c25e866b254a44f41f2868b1b7a1abc01d846687cb3a8415c866b097a2a1c1f2915d22e243141cb91a5812640128b8c6b10b5a16bc8b7c22f008238ea8aec66b24a2107473580a1013e0e5a89ec1af009a07ac68b88be87cb2a1c26b419d8572040c76682b91d4206741ac81030c9e4c4c25e866b1cd62a1c26b83e5065216ac02091f6950f396c94e419d857244f40ce472b8e562a1a89ec1031d99067615c8359020643141cb80a101263a8405a819d246a396c0ab84bd088a19ac26b83e51cca1072897d2d10bf102e67ba8e8d014602e40ab50c582f244f2750c4d905730ae4750837d118e4314191912ea18b43142705115918e37e61558df8a18b0ae48d28ea0a0f30e347244ea1a5de3a84359864b1dd20ae27bfc56522e13a8683c92e320f23dfc15c9153069e17bc5788ae7091e3a842fc50799efe0ae48a9834f15ee2bd45768ae3091e41e284fccdf1d09424e0ec8bcb1d8245bc51f4f7f8572)) (q (ReplayFast.packedGroup 6 0x34aa5d8cced0fd21d8c6788461215e46a40b08bb09c3f196470f4e719a9a217c08c90ae9cbb3f045344e4b82323c5270fc2b11e8137de10682210619379e022804902ad375e0158e7d22d937162938f689467279c5128a3313e5369e2dc8e4487eb16e47f1858901f60fd26c3c49b093a34a26bbc5f112a935962f888f69aa31af467e4d3183c24aea14ec29d07bf19cc32685bb0b72156473d8e45169e413487f8d2924fe1da41ef82c5224534a60f181d100552ede06c922887eb16e491e864d0b761604321863d07e92ed68f68ecc969f19342ac91de966b361c2554ae987fa1602570c50324c92b6e2c483fd1d7111267658d0508912abe33683950a461aba53bcd6d0fd21d8c3ef874d06c6134c90d8de293a7274c7e24a458aca4d3a4ffc49709ad1cc60c883c6830704540c1472b8726028a1c5c3890716028a082c35b04c103f608280fc89ab19542838d3087eb2ee425e429b8e620a6a14ec9f70cea0fd42e5829d0b8e1354491872b0f57136456f472b8caa172c33a8a4514ed0a76557867307ea172c33a85bb0b72081418c880b0f560a7426a872b13fe15d42694aaf87ea171c2e58af115560fd42e5867509aa171c6b687e70fd21ee43b18923031243f46ae8ea70e560d747e28ae694ef27fc5e585f8948b03bc33d90771e7a1f7c2bb86311fb1274e7438f90937706f4882491f81f62ee21fac675052e247c1fa8a4509b2285c588893501de26ec5a986551b124dac59591a3153526ee7248f77071a371454d491f8cea0a5c33a83f50b9a135448f8655148a27e426c92df21364dac57191a3150103f607e802a91b7373446d8de28ad70d8c4e943f5937616ec2b583f50ca20af41ac8935155e2d2c76693572576195c07380ff1c3e040c588867314ee2b2c9bf8b5315b62a6c1bb8e7126c22caa56dcbcb064e2b6c59585071aca10b466f8ca10bd92b6e33982bd0ca24d3253bca771b122d4c5958f851bed2abe52283f494ef062432a90fd1bae2a6c28185071de22caa522c3590b7616e476692bb040a1eac70f4a278abe28ea1fac3f513ef19d414b43f5840a15ac50b85bb0b720fd41aa83191116202c5a98a9b0caa0acc49a936b224a134c58880e7037a125c8b784bc87eb15ac2dc8acb126a27dc1fa8b5293ef062487e8d6d15361f9c3f487b90ec63a9c6ae8b2b06ba3f122b5c9f706b217042dd8ecd17964aec70f856b0b7208143d549f78cea0a5c522831913ee173433a85b9040a1cac26a89f9123e0acc32a912509a6289c9b580e7037a2b8c56d916f1d8d291e07d9352948b27dc2e686750e56135455390fd123d28ce1b18cf293ef27dc1bb8fc5069e17042dd888b10162d3c5948a278caa141c36c861d1a6127de2e68aa70b9a19d426a891f0caa06246f349d39ada1fa43b18cf31383187c1d3480b86ee0c64865429d857a0a7440580d3061926ee57685cd167922262f889c09017464494047d18be2267a3e5c5f1129919de1f691608b632cf42f889b28ad717c44dd44f3a30e0a0496b4295869a496a105c2b704160d2414a85bb052e13cc189450f863e481c15f8d29039e077c328855f1aa243ea15dc4a120210a561898295148600442d88a770fbe1cdc10582b70a1e0aec4fe450f847a3b5c1a482bf1a9624041ae83791dda0e6c21a8f0c852b17bc14a820b056e0c4c14b888f069213ce152823d200e49cc2af85ed1dae076c30484391c7e451a14ac2b704160a5418989f9002229dc3ef8737147e0aee15882d5037a4a1a14ac0110b6229dc15b83130fba33bc57a823d052a352c8b28af2852b08f493985f52416352a105d1e100220adc2d8856b04160a5428785c713fe0aec27987cb15cd13ce1b485c709e61f42287c56b0b62478400882b71016369c6ea87dd19de19641b49097207a118433b8897112a2b9c28785f30da637641368bb0852b082c2b585b123c20adc008829510160aec3e5c7cb1ad9202e09a834f1baa1f2c55585f112fe202c1ae823d0685202e6ea87dd19de0e6c78085f524e62aa23e5c7dd19de04d46b5834f207a140c25b864723323b3c0b9856f9b264d7214ac295052e171c4ff82bb0be6265403f87ca852b369c6ea87dd0e8233bc32c8369212e40f4230856f15ce27dc4448fd31b6a1b4c42f914b1bb20a540ae8ddc8adf37543ef86590cee2b7c4fe848f056239746da420b856e00441a782bf0ade0adc15f820b10164a8c14b480b8ad6369c2d8820b0ad647849bc8dd50fba33bc1b4924b0bde1f4626c8af084170adc2b585b123c2202c2dc829725be171c15d8ae70fa233c49038ec10bea082c946480b856e15ac2d891e11b4e37543ee8cef002235ac84b85f506261bee15f8bc50df51f46073880a8df73af4098909e8ad716c48f082b7154e15ac37d89f88f9749cc63c85f5037a318a37dcaf50be2264433b862500fe389c0de8c788cef0da432c839b0c361b4a2b5c5b123c22a9c1b482b70cee15ac5718d830a0e13645764677856e0afc008834f15b619dc571856f826a15ba33bcaf50be2424c4c8456fa6c23b3c0c08ef08ad70afc81844f38a0e0ac492587f1176a1fd2199d32b26250cb61ad82ef80fe054a15bd2e50ad60adc39584d509e615bc6bb89fe856f0ccc2b58011056e0d549be82ef22e229141b585ef13fa1f2c84685f30242039c196899485df0d540088af9147e) (ReplayFast.packedGroup 6 0x2b262f98aca951f4b745ab48898bde2b222dec88916a50e861d08a8f1b122cc42de8b2a9a3b396c767817d0681335e2f985ef1395333e2af85e9050216ca489c33f073e21c619f8179068907fe44991ed0abe07fa16dc87106b2077c1908e5703ca00ec1138221042e0b6c0ab81551d820b8c0c981971dbe01540208f6285b700ec68e85dd0ca20b6c08180ff01f22ad466b80551512023c8dc902119be3b44489891d199d3b4607f80f919be3bf480491ec9d63396c0a84d099d9634242f34e5790e2077c1168221042e0d6401d8e5702ae0b8c8998193032e36649744e578ca20b6c97f4d1d86ae098a594cb29137d335e10592ac83ff07fc77e4cd38be22c6a594c5f116a129160ec835090e3077c19081e506b2395a2d0c5b105cb17cc2f789b485c3159c15d427984f20ab2160c40724790aee5228cde83bf0d640ef88931ed2335c80441df99a63b8c16082e101f239440ef81cf21ca334c15d8f691a3a018c03092cd02a6190c31e841d0b410aee1608e5103be0b8407c802303ca0784438839921ca0aec14b920a858319149668f69003a2ca466984dd21ca19149668f69003a0b041728eb10bb92ca60ec8b2885cb08bc76882e499af439466b493d927a17c447a51ab8d72444a872ccd309b219448728e51039e077c8d58f3f1ed146ae011930aa1cb43947b4808f05c94396669801d0046194459484390a86476a861c135094a10fc27f50b582e64a627a0c0a12169347e25090e499a7334c4498f692012334c4498f69057e159468f81df039e19448388cd7a0420b92669c1e519a63c947b44cd3a1864022667ccd31e82333c2128cd499a7335c6698cdaa2e307847e1510580ce0f8c7b450c3a20a0794328868f235645c486192818052009c1f08dc103b244ec8f78ec8a357491492c918d9ed244862b28ca19942143a882c06708723da2861d3231ed1408604980950c293f2e32e869721861fda77dcefb16393d9e120850e951f4b6c58d4a35951e28d41b18369145129160328099148937062f692bb0bcd0c7e18f8dc111e5395e35f8e5699a7107c6694f41884610846684cc5998a17342e589349da3024c1044b29857e47ac6508b289ccb10741948ecb014249ea705c09d01220ab25f9c66b0c1a4632594c6450a1e47aa587d2cd269d29162b292ab1a3a1852287c4390bd90f362af8e6525c50e862e385c1161e3624594437b825a0dec8104351a65e17c42f98b50848b091496f431f8be217cc49a42e59c2a015401e82e483cb0c7c1a8865103ca4a045f982bd0ce6083418680550226073c0478a45235507967a78f69003a009c1a8803b1f960154049809105560f341e186b70742054c28781351da2337c96f41d39ece074c0f28f40857719442ee82bb1ed1168670585a0a1bb38e498542c39e22337a07ec41901fa448416182c1220936466c884e121ba0b8a986c4450bca097a985c55f20e14bfe337855f25df24742da5071a0e20aec01552e5804e10227e5d3051f95352e1218d4aa5c73bdc2f64cc5927a172449b458d8b1a163c2c88cc48b1b32442c68c9aa5bf07e42f452bb850a0912955c5e90bd6019c66f4fcb9b660b92758c3fd1d6115860d08fcb25e103f632285610ac603f417051138cc60c848894b599cfa47a47b649c796b217c44e347c38f8619e2954ce8d1b254a763368edaa52f3f84200930b03ce4d4a946cf3314154a1e7999265a002039c55650418a0a41028a3d129228e00aa92dc5f1128d49460e98c32a49f34a482d524784624af291ec3ff23d547467f084b1238f040407d8e7ca28f04c4862932ca2773ebc90191da9df717c44d2452d8a5a3bea880ca650be2258a7d5c9710be22a32773c33326c939361af8f8283af07840eb4be385e63b9a287c8930a1d1bee44986fa87070df41c14bbd86a6471a5dbc0211c9907ce22a81f2831f02bc0c741d7a3a24cac0eb44b989722eda57cc34d22010bce33582f28d931aec3644ae980222be2557c6b5155d156e2ad8ae88e47016c5f146cb89361c8a18dc31b1779144e02885128a230144365425780c2095a0b3c1670a213b7624f8faa9cc70a2c7314e4d803639321e7c0ad1db909ce0b083ce83e705840f9400984e600221a3c3472275063e0b0818e8073017c01c50dfa64a437a89cd139228d3c2e2eb8f0aa3a34cac8e8521380ee410a8f0c66f0c8a47848f550dd8c8e0b6c86e520b922632f2903c3691979480604c9354a3c310642db5199857a19c418a8205061a19440898ed9232145c60ef804b05c9459632390dd8e464372882c0fd23220b9287dc52d19e9437616080fd180e47aa776c391071e3bb2295ce430a56493a865c199246e03549594aad87da2ab20f4c34f02ad075e0819369097a07a40eb509582aa08cc8295093a5fe24d2826c29d14ca16f45355031856228ba80cc939120e0da448c5013853a29342e38a48a02305e43f64fe3825a09040514fd9826247f209bc1371fb213f432392129fb304dc27f4fc58cb243727b4cf6703be073c7a04f6786b2394417280ff23d53d061ac91ed23d60b82692c35b026244a40aa8d2502a201cc2a383b904663d9a1fac40107e9290614e8a410b82290a79ecadd0b822b7a105c6750415075e0eb8cea9e1b3ddc8de4f0b8aae48fa779c64f248d3b5e32a86969dab19347074eb9a002282a743c7350e82))) (q (q (ReplayFast.packedGroup 6 0x1e842f9888d0766140c77e835d060a1fc44d2905f13610ece79a902f0336121c71f8bbf0ada49bc09683b2911b17cc35e8d390ad217bc4bb8ded111a272a77ecbbf044e15b22b7cd272036499a25bc1350ade12da766cecd22513bb672d8117059a49ba438c3ed0af501f61a6823d18f201f403b850f00c244d489c88711dda0af421a85ea9dcf0d3411e900718f2143c030807d226a44e47a080b69db317bc5054d7598f235d403e91349da708f44894ecd848644e2760c50326bd3ae62e5856904153a1686789449ca317bc2f989509c9f17d493949ff9f6627fc7ae4e198876242c57c8643060937b62f985ef12cd371624c8db19f623a742fa91dc911b37543ef874d1e764af42fa888c8c1708f4939860b1225364615990308b0b0b2c2c2472b858a35d2355c6b5155e19b415e86ab024e14843954d759cf235d480340fda6e203f22bac7430e6e15d48674d8f8462423a6a5c5f1129134c614e8d4a9a4b272c86b8a729a3f35bc8094d0985560a8c7a780a28b0b159c77e457386b615ca2b1c01b0b09081e2b18206994315947b3450f8aca143a1d9c3b3222930ce365922c983f03e49634bcb81f23862289c0350a250bfe05782fe976b3d249424305860a3bc22c2c0210b09095e0509348816f02dc12b4bb382ae03549024b598cb22942462c23d15f2231414a84711e8d240611e8e851202366496f4a45869e44324ffc5f524d90ffe7a28fc3169e0ffa4acc5f11331224e0fe8efc880f190c8e384bc87ff101c1ff8b588e3f006408090aa840f0b1c1034705a0e200ac323841909ad06760cc90cb033919c63268d508c6744d401584bb1a49184e5499001151916fe75c8a048b534a3450245a588763ec43c4823b00564d2c27f8e9d01c216a21c9c26f0fb50e162dc8e7a86b31ab435784bf0b490d5e303927686970e5439543218a76466c1c9901c862b363c6d88dec85c710d405142c1a5ae4abc89742bd8c1e183405141dfa4a200aa0ecc6b7070a184a081c331244e39b207fc43b24d213f432186a11f6103e607f81e501f2444c8d5868b0d66077c7279323233103e607f8103057a194418a8ed926522f2c07c8f4d1ed1040e19081d9020613820ecc32109c20b040ec835705c603fc71c9164858303e4160835081fb1ad4303917f1ee245cc11b80fc864303fc7be81de85834ca407fc1e50ca203fc19084dd06b23c947b482c1057e159468f42c181fe0c8426e82c117963b4a160c0ff0c66077a0ebd19b089503fe07f834b03ae34c45e582c083af03fc0eb81d9066701fc63c41e180ea11320ebc0f906a2077c07f834b03ae3b5427040ff81fe077c18a8bcb06663f2207fc35901f2194470780ff06a219441ac8e0f01fe3b4c0f28f2503c236448b840ff83ca0d6479281d9242601fc76480ff0aa90cce07c81d72656040c1998c0706b21b2c52291e287433e142264183814614b41ca818285bf10142c342c181f20d42122c95916a908660fe8201048908462f685e70c1e3bda07ec523072d03e607c82111796077c1608fa101fa44142df40fd81f208441ab8bcb03be0b042af86071e2e19d410c8215211603f41d0421981f207645e582c11e2e077c1ab821105be3d443038fa10abe19a4131804323d60f8c10d85b6842303e45e581df0582181c99e855f0cd23c5c1ab81d90ca2402410c91870422098c03e8c3323a600aa10cc0f91796077c1608607267a3c5c1ab81d90ca208a410c826300fa478486e40ff853e08ec33880ff23da402421c928124b119c684a8156858303e40ec82c1057e3b0475e814318f10b0616080f91796077c32883571c1e47d2160c0f91796077c32881e506ae383c0ec8ff502063b9c7af86410c8a342454389ff1b8a43ec53f40f981f207841608315057a3942160c0f90ab245c47a281df0cea1944160835924390e863f584e08583194416091368577308460f41ff99be328401541cfa556019466f8bb3005503e60ff83a10e0a07fc15e83a103ca19447668e5101f219c410290d90612157c38f919925aa480207cc1ff057a0e8472881cf1d9a03fc07c86511f1e224c5da8f7f05764d3a7c7c1ff07423e3c7e4c2bd1ca2073c76680ff01f23cfc15d8ca117693e3e1d083590ca2383c769448588ea3e6a0ffc1df090a0e8433a81ff1da70d640f28f252319352e53285c114c525de4bb85ef0be625e24bbc9770be22a6a1d0c31503be0e84242c6b51f1d0e860f283150cea0e84242831f1592352c2f88a9b167a3b4c5324d4b92ee26cc7698962890b079418a867507420c7c56485ef05ca17cc0c489792166259a1d0c65103be0d2c70781ff9126077c0ff8f690ca20afc7bf41ff83be07fc76081e5057e224c328913f02623dfc8c841ff857e077c3288f7f03be079415f8fc901ce040c56490e5028604d444980ff01f2337c16e802b03fe3bf41218d4b042208641ae9093090a0e8432c904c890b12147c189b4a12723cc8498484a1cb0afc1a588930ca20d141218f7f23d93f260f281df0bde2b2415f80ff112619447e4835d1a963dfc8944fc99f9216c418f86231d9d3f2633e87e90ec60e9c14989b31f0623c2564cfc90be22b227e4c9870bde26127acc43b1eb23b72768c49f26053b3e0c48d6285b747fc8d0875d0bea1d347e4927683bf077c16d81e1045a39ea219c43308763e6a72bc5f11389) (ReplayFast.packedGroup 6 0x27f42f989951132157c03f90e5037a47347dc8a8501ce34d49a1933b1dfe22fa1c4caf50a9e004458189fd0be6265414e87bf21ca06f48e68db71f7215ec54282af01ce0fb473c83890ae5439603f80110cea155463c823120ba4cfa870c2d70c6243ba86ec6b32689079e33c8dd50cae2bfa0eac1e703aa00aa6cecd9d02ad10661fd841907d501263278e81144d011602280490032379c6b990ab0482030a0f5c1ab01f207aa86ccebd0c8a242a86bce2f04ae3bda865c6bd1d29428e1ad8df504c50b8674582e0a12b024c048839685531f7c3ee87a119de27fa09bc43b026e4964154433986720b3a832c17302ea42c230ac2332042419430a5093846e098275bc1571d6e0552845c01925c9417e1198e00a05f00ec94d8db32395405e3458f4b02aa05bc94c4d5388d618524c2c9851aa626ca2dbcdfd0b6d1176648845d192d1c9e14e839a834b01440d2426f8baa1a1a0d2c1a504de1c9a6abc5071aae3cca6aacd551d4d0ffe0ee82a5202e4a0c27081dd07fd3ade0b78f029aab35547994e998ce63ada6d7d34b1d5914761648e9887031ae49a2432186424932151c6bd1b5e0e041518df90a3a466c817505992a617c4511504f92b22c0a826c55925bd41061f68e44a063196c458502d9bda49d280dc42d2325404e890802b1a5222462028fc28d2b15647d844738a6a224434a446d88da11ca803c9ef031223e27fac6670baa3f6c7dd85570c9608147c590a307b634a2571cae90a0e2b8a7e4c3fd080a47a27ded20308953e860a1825e9f1f0fb47b14cf999f248d2687c48f1a1d3da67d791db07da10b46a34c25891a4c0a610c00f1842094c612430389860c0a480c2c51cf23cec75e83891ece2404153936e9ecf15940988cdf23fa01e463c4f3f81f23cfc94d4eb78592490a5e1c11502ea2f0c75b4f5fa14600aa18dc2c506ee0d2418d41cd858e0732398c10122d212f21c0c35507021cc20ddc2c703fa06bc78481ba9ebb157c20c84391eb90b86219926902660b827aec3fb07d53d4604980750876075a7a6c21b06193d1e21c92589e7f0b240698f169a6b0b1473c42a99ec60aa48958d349e770b141c68e78839b073491c4f2f9d3a10ec1b34f17840a436277ec43524f53ae616288929a270ab468992d89d6308ec5da4e998946483a190caaf0cda0c82726d34b1d39386e00b80230812491233bc49f0ced38261bb902c9bff0d3c8838ecd1bdb0fec21c84469a7301042044d2580f641622b7cf3f01f23ebc8ed8435177e064c2b74bbf80fe0d6c45f8bbf02a5223611d855481ff349403f835b01f203fc2b48d390c9e4b442a18547111934e6692807f06b603e407f8f3f1a7222fc6cec1531a93035494d4d39832615148ed84350adf3a348fb856e9a4b03fc1b2c4d906c922362278bcf02ad12160f581ab1c350e0e098834486cf12142f340ff8ad203e444680fe86cb03e41c140ff986e0d9433a836709c210ec968871d1d321afc07f8fbd0d4204cc11d81ce86cf30dc1b2835b1e4a01fc33a84e10c9e4b4435f83670abe3e849b886070cd210e438f933d005633ac07d8d4886cf15a433a8c3706ca13841ad8f25064a177424b8e811a7206f40e68d25186e19f43ef87370bde0d9a692c23d1a490d9e1b389e713b627cc5098e4d11f934e62aa8ce3045d1a9e0e681db148e47f21b3cd9105a90d961c18c370cea0d94798849908761a9c35f8f2f243e1bb48704365986e19f43f487630fce1ee42b485ef0be62b246f682e5063e20ac41689ad031235741d685390a6e0d941b390409a4b143c8fc42c18c0e0b0426288a09a13454c09b47c1a0ee03bc47443838ad217bc2f98e51063e439c4d04137869e0e0c32181368d4f193c24c87c108763a049348e9d0266337c7d886a7224530de07c8198976b34345da488d8b96082a2b6c07f20ba0d54446922a83333ae40cc43b38abe0eca154c0a1086a49ec0cdc43508d6111a0ccc19b0c9e0664691819b0c9e066403f867d0fbe1efc2b68191032a0aa41f68f1107763d6c7648237037a028c2bd8f61086a153423585e6855315b40ca8191033249647d7924508ca3674154856f846e3d6a2b6c19b03320d5499388bf1a7203ec2b783fb0ad915be0cd8199117e03ec1aa8d39264e496421c856d805608ec2b641998ade06540cd8199080601520ccc19b1fba15bc0cc8195029211342278435091523163278d508adf0d540cd8d39264e30dc2b484970ade14841fd91351d9a4a8c46283791a124b7c6e588d502a1342631e8cdf1a12488a2b7cc3706aa19f43ef874d0e6e15a42f78e5112ee37b4692836b0add148629080549a7304048c54d098c9e03ec0808cdf25be090c19b8cff99d64dca61bcfa703352efe06a9228918b3824758488d832a064403f82a520ba3d6c11b80a3086a49648ed9253201243a22b6c2a51eb5148e462933a8a4302fc6c04487a01217a4121802a8767366417141f786aa191490b85670aca07dc89483b30096055a1d9c5670aca191499a81f70bca11321c1c43b2375066e0cd91f485c717a42f3824105c504de21d8fb11de204d409b8dfe833b10ec09784fc83370ecc0cc86bd06aa1a3c67f8635209e066c29085231a1215b41c18c3700ea06720cdcf35205e066c24392b487670ecc03f819906aa48ac82e43b383321af41aa868f19fe18ec33e87df0f2e)) (q (ReplayFast.packedGroup 6 0x17bc37d8b4d0bc6178411d864d20ae383c8ed925907fa3f240158e0119ee192237dc81b16ae17bc8e08b4c86f31bec12b8ad30f9e37346a787370eba0de23e7c7cf04ae2b4c44b89c505262d5a44bc7cf101706f48ae47cf84ae2b4c1b183a711b61d740de874d1c5208c4128855513890de612b8ad31bc609344e2835b23fe378c0c2828b05de3b24090896c84af0de45ab82571542206c46c85ef169a156482b8e79047a143c89a437984ae2a8440d837906fa1f3c5a6823d20990b86923927684af095c5ad84b7151d095e40d8a8f101629b432e836b04ae2c645ab86710ab22d1482a8afd08f642741708b3284af2a3c40d889716661a4421d91db0d2a095c6a94897901629b41b58a8f112e2d1492587f50e9a1e8495e922720e9225e3388a8e9117038416748819102492a170c49705c1206e72b8b5690170a8c54747cf8bde2d5a37dc0f9143d1b267698e7905121bea273c0ff12ad0ffe71c8d9887bf285c03f88471c921fac008835d05120f7c2e68f81013e06147bc43dfa38a3a3491840e58c86191407241fb897648a20d9c1fb0366244a1e2c5f111c50f0e4f888fb031228421ddc65722c63caa1c4ca2501f217bc50d42bb98420aea1bbc675053a30dc19243019a320c02187ca7103322992151c2a3042a0ffa151cb4f061e0c647a28b4f0ce6193400d80290376130c151430f83ee3d1480942a3805647a48db416789ce059a10ac3191e6a0a8a0fbc80b06360f7c8668131061e0c641a482c52642222c40588d70482090c1bb831b074607dc1e283c30d1204fc339844b089a354c3b48ebb0bba1f3a0fbc30f06320d2416280f911ae090c1bb86730d9208545d183bb03ee2c3c1c4864887bf0f7c14b47cf997a33346088cb30f9e3212187c8d7219a4bec40d86890bca0c641628377099e0c3a40dc8d70692178c18c8241219a0ddc1e383c501860aac56c834906320ddc1e2832705ce1b247b98215174a2e845cf8b99174618743abc27708c237bc34987568f57065405146c98ce638221c4d18b00f612e422643238cd642420c1c183064603e44fe85b916020a741058e7b037a373c521418386462c0407c89fd0f562a14159907f0f562a141918389160603e43648aab13fa004458088991e72060c8e88adf1ade19f4073881b0fd1060e4ca832316020e24581801101f227f43d58a850d922aac82d8afb0cae19e43ef87e90e9a1d8c491835d13a639dc0908183030a09541d6418386460e2458180f913fa2c043d58a850566195c6bd80e7112e290c336889902a2053c34580750d5e1ab423a860f0305274e12889949247486c36948978f562a1419180f90d922aac4fe8b010cb236d41af8fc70cf24b9c07387df0fd206143a68763117e33944ca47ab87122c0c0088323160222641a788971daa0e3452185591f86342425883ed15ce455456f438d869e0e34887910d02621eaa44bc38916060c8c07c89fd160206f46da8a43069e44340d5910f02620b14008889903c622563268dd68d930e245818573802212de32686b719f90e261918b01096e2aac0f285730712082a2b9c4b7155607944fe8323160237543ef87370ae606f46e68a850c9a384c57887df0e6e37345428323160215646848ae721320aa22b9c323160212dc5558dd50fbe1e5c2ac81e513fa12c42c38adf07da12cc0778922896f226436484b706ba0da41b18a43150a0b141a7833f24de04c42b987ab9122090c73e9151225115ce1ae8363150a0d3c1b48a43058a0cfc0d5889903c619342ac934e896f1b242b9853107460c8c5808dd50fd21d8c32a8691112e226444a839b0fe237641d385f504da1184281818502c202b4386927701f208c44fe933f069e12dc573909b0f551b261918b01041603e41c4457386460e8c34886bf15e22c046ea87e90ec61f7467787df0e6e1b2407c89fd0ae62bd416a82d91b9a18c415780e7150a0d3c4e9922115cd2bd61d18323160237543f487630d2206f488c8a85267e378c11882490aaa26522b9ca4306d215ca364c32307461a4435f8af11602082c1c486511dd2248c87e8a848b2f361c324457386462c0476b8d7d0bea140c283935f15cd0c8e26d8adf0d922bc44918fa5155606241918b030b2e15cc6b1831308ee3da48ed843b15cd1b262b992550625165e2b9831306462c0c2cb8a4306d21b222cbc35d0b2e2a142b98af51a6a17e22cbc57315ea0c8c5818363155617cc71189948ae715cc491426f8cc609ba2b9c5731b6e2a1426e8af10b2e0c6c55581890ab23eea2cbc4db14860c8c58184dd15e2165c56f80ef0cca3f6c55585db1ea543a632e82ed23aa357a7edc2b106d2460a6dbc4dd0c962bc46db8aab0d7633f26dbc32316060acc1b18db68b2f0c742cb4fbb858a0c8c581864b22063dac56f8ae701de35522cbc9230b2e0c8c52180f913fa0ac426d8adf1e5a2b9c2ac84329ecb06f473d46c986ba1b2455545978baa3eec0de80f913fa3f6c1f684db124645ec56f43238ae63d9454286610b2e0c8c55545978b2e2b7c33086b31246439426e8af08b2f3d942cb8a84a1cb03bc8ad90e18e6e1e5c8704f6589ba2bc407c89fd056619843598011268a176c5218f6512462aac1af8db7a306136c0778ade8ae703e44fe438980222c0c32a829d0cf21f7c2b9838915f515ce008829d1606195433c87df15ea) (ReplayFast.packedGroup 6 0x647ef815f8a8a417c68a848b266e0d5435d846502aa3ba472f8cf480db004c64a80af18c201ec68d40138076004a01fc00d2009004e0098c8f015e3844630401d8156377c036401397ee02ac0068013083e10946488c99044a01541158c73003a322c1298721201e1b8c64d86cd04da4d02009cbf702be007401f803d18e6308c0b28c990aee00cc0b487170ed6403400983f882d31b7c81f41658456322c39086df0dca1dd43c981651936403c5dd8c9082bf003402a4013802603bc0e540af801a02bc61a81190782308a057c0af1932057c64a800d200a323c26682250456324401d8c7319162fdc129872e82bf02bc64c815f00c60034112803b045631cc5fb8c8b00b2029c9608721191a1b6c26684c91c1a324464b845d1936014c0b08ff6815f057c72d817700c600342dc829d099a401426480af1922323c22e8c95084238dc3bc8e1523661eb463984130aee16342e940af815e00342669005099232446478c9708ba10845dd85331a21057e0388185027300ec0a74071878200364b6800d192e02ec63080bf192a14cc22a8411014a016423f878d0f161e4436e8711031e01b4000803104e631cc10e8c8b051a01c2006c139001a323c0598bf7006602fc64a8bbb0ee61b740f9400d817e3254006845302731314648400d82be13142648c35056e324409c86410822029404a8093017a02ec6458c6102ba00341368c9b0d5205a471642b7827202ec15b8c6082bf16b46468139082202940af80bd191609ac26284c9192230d400682b78232308c07c80d703f507ce05989c517ed04e60f982ff192202cc5fb8139191e02fc64a80bd1916104415b8c9b0c42060a15bc053017e32542298301191a104405282b7203e14c423f877117750c0605d8c61017a322c02c8411017e3254052826b02be0f3c6f886db0c5227f464c42b7817e325422980530822138c15b8c4509ea10c464942b7806602ec63080bd19161f241358301191904e605e8c8b01662fdc05f8c9505fe32442298411014a04e463987210dca1e4c0b28481193618a40b48c98827307cc20880950122023c5c68041098e132425f91f10fde0c3492b86490afe004471988d509b230cc26d852f02720ada17fc4c503e702fc64a8c9703e614cc2d641f3992e169c64880b317ee16b402c8053017e325422a8411014a16ac0f980bf192a115420880bd1916099c64487650f1e1dd44e941f399360bfc64580c118c2014c20880bf192a1a7c2fd87330f1e1e2c22f87a90c0207ca2fdc0bf192a115420880a50bf6117c3c7847e88bf10443ba845e8d3f318402c80bf192a115420880a50b5709cc2d542ff80b2014c05f8c95082209b431082ff0b5b02ec63045a7992e16b405f8c9508aa1d943c686dd0b4e02f464545a7817e32545c6826d04ce326c64480b317ee1c8463981ab207e323c02680bb0b4e1a7c63045a7812a023c1ed802b083a34842d391d28b5b16b44b6c0b317ed1d9620880bf192a029423f45ad817e325464b84550822029402c84cd186a013c0b586e70b571e2c23f4411817e325404a808f171a25b42088c99084a323c05e80b3017601041ed84c519162fdc630841d099a130464b86290a66058461a804f0eca09ac1368267191a326c64485a70b560cdc51d85ac8ecb02fc64a845500b2029424145ad84d632343038d8a882325b405f8c9513be16b42d18c8f1d9602f40598c9319162fdc4fe86db0eca10424efc96d1936277c64b84cd186a013c0b580bf192a115c05280bd0166322c5fb826d00b236a44fe49df898a25b605f8c95014a324405e80b30176014c229842319162fdc6308c9900b227f436d86dd02d2326c13686e904e625b20b4c0bd191602fc64a845301662fdc4fe86db0eca05a47f98c9282d302f464585e3191205a44ef49fd8e42277e1128c7293a749f42f18c92938b02940364995867632224b6c15d192e132461a469f9fca308a32fcb730d1d011612191190ab23d14326834f2012179c02291351d9a00ac8cf8e7f0d3e474c05a40459122011482846438c961acc77445a58cbe0da42fb8f94846f01fc7b1813308763ec499e85eb0c86191431b863d046e49a42d2876904c5255e0aa82312151095e09a823d04ad248e159867d1e863a8483e491381f2280a47dcd270e6a36e4159835b0aaa3b24118828b066241ac090818505dd238e9a591e5005504ce09984a724d123661ad826304b601e475848d7837a0e1244cc1bd112f0a4c713481b8ab634a456d45a5a3b637ec27c437986b60de417788bf01aa16921bcc81b06f2169407d8dbb09c116962d2855920ae3d140ea888d005516961fe8f4686f3206c1bc835b00fe05540b78f451036156482b864d0d1e470c8248dbb0d7e16948558edf01c642fa40dcf450c9a0d6c03f8e0f1a16277c7b082371d190de603f8029004e00741fe913b228a4a2212bd359206d049e0938aa116ae17c44e285ef23862d32093c81b04ae2b4c0938a6d06be03e41bc8a1e8f9f0d6c03992eb14e91bee37d80e71a4e1cd439b8db90eba4e0471446fb80fe0d6c45f8155030a418a093c12706ba206c07c8a1f04ae2b4c1bccb570df617bc1188b4d1c521d3c3a68d410eba07747df8d26824f0de45ad87cf024e1a2440d933d16ae23642f78b4d0ab2415c80492408f9f0de45ad866d16ae206c46c860d06b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4654512416786b6066411f83ed0b7e127c0b341cb942e287479587df0f421e5c0cc85310cea072c35f85f312a20d6c11f83ed0b7e127c79786370d1d08fe0cc823f1409072e0cc8a05143a3cac3ef87a10f2e3a2c2df83ed0be608fc4a841b5942e42dc0cc867d0fbe1e5c2af826507da16fc24f81b5039509960cc8a05142e19f43f387b90fbe1e5c0c190eb07e612348b085be847f059403f8f631415087624782a8839736c451241998332011496881cb031906660e58a17109e289426c8a13043a0d540cc829d1baa07cc3ee87e7141633bc3dc84d51f663a9c2f984770bea06144a88ded220e0bbc99e88bf01aa486210ec4d90396285c33a86bf25a239420f9c499026637147408cde8397136450984011b4e213c33e87dd19de072c51281f31416126475641f38802369c33e87dd19de1f7c3d0840709620de44ff84d50a0e3ecc24684770fe217d425e835d0bd203ec6ff81ab2025072e4278401080e12c41bc864f008a1c6489084971f6a19ac48f418f89123602022c18f008a1f7c0d1c67d19da0a744ed4045940a3a2c505848f0d6a284c3458689109e1e5c3d085bf02ca0fb44a885f3142e15647228fc30b72429403d804523be068c8908d28834744341628243112901167458a0b0d6a284c502848f0f421e5c2df83ed0d6e05944f989510be6285c72285b90cfa1f9c3dc90f30d16429403d85a913b61c3c4f380450a1e49dc3519138808b01d435b86b5008a178c306848b088d063e33586b31446063c85b83f5142d063e3598a230d6a284c35b89f311fa062433e87e70f7214dc281853908ee213c7c1835d031e39ac24b8e81225e37b4816811312f9063e1ae89f3109e276c1af8dff13cd06367288a1682ef0d5c45084d1256105a675181330876112c8ed8f5900f6337c0ff823f0f11029e2f785f1021e029c07c894c82cf44cc11b8ae11d3905962479286814f03e4053810f0bde280c50d8d6d0fbe1e843cb8655108e0d6c03f8165141208dc7b185f507da1b6461284aa82cb36242479264814f043c2f785f101f2253450180a71e764dc470c89d71f8a28246768d89091e1f7c073818c814f17bc08780f9140617c44a6816501ce01fc0b38a091b12196432b89d7142a4b2c2f7810f01f2280c0b285f1129a01fc0b38a09091e0d6c07387b7014e0f7c50790070a72188c8524167826636aa0b2c5ef021e03e442385f1129a0d6c03f88bf02aa06140b781650ada27ba0b2c5f10bde03e44a6835b13ca211c85989d7053a19f43f387e90f721d8c1d686270a72283c3558f5107bd043e2f7816502d2059c0bb810e82d305942f7818f021e05a407381a31272439c58a41a389a635b40de87df033f1d340af418f82ca08f42f7818f162a19542aa89bb0bde227c0b2823d0a1e0d3403f85551fb205520c7d0e71ade24e40738e191ada24ac3ef848f031b1e5c3d08aad095505de79d807d037a373c48390e71491059e0b480e702cd05a67e08d1f1e85059e0b2807f06b60acc2f781550242059c0de82d51b9e418439f82310fd219f496b8d3082cf22fc0c282d106b6007c0af8ec90e9e1d3414587e10eba0eb433d80a70ca60ae20b2c5ef0be20c7c873899e82bf0d6c03f89570aa9043e48790e71515043632b87c30b3102ae14e8dd50fd21d8c85c8726814f27bc55890e71231022e03c825e810b0d8c3934071961601c41bc899c80e317c4586406d897603e461885db09c101ae746803f8a363b6c144901c80731adc814401d8a560c8a009c09304fe37ca006c01d001a00e463085451a0d003601c8c6100e200345c68013003a1bb401d806c802700fc6498c9107ae1164035803f1926324461a808507ae116420a807118460324029803918c2017c009800d171a043c7f6810d25da0b9c64b8c45191a018c71e858d193208946398035085e1e14362819f0346322473f8d85076a0ec41dc8e0704c5021601f8c9307ae11647eb406b8da21bda01cc01d015601c4611803b17ee3f9436f86dd0df200e40b28c90807300e401f8c930156116c0b0805f00a61ba4053806a807305a461a80ab0a0600fc0388c230072032c622817702be397c09d403982d230d40c78c8b043a31cc04580850dda323c0558161007e324c0098167191209c40d18c9b007247bc38885310319059e0b48c35031e322c13286ed191e01c4611806502ce326c13b8c8d02fa37f4648803b17ee08ac64c8fe51cce449a0b3c03f192602ac22d841323de05dc29881671889063e006826b04ce09b46468c89193601947064169807e324c3768c8f07a601c461180ab08b63fc437b8783007e10bc649415f80c6003413280a308d6326c13b8271132a3232055c0ab003b007403540ab992e0034670403f80762fdc01f8c61003a11940af403f807e01ae01d8bf6807f007423285451c0100be129826d0c3e01aa00ec03f192a323c00e841f0155007664a8c8f00e2308c017801d015702ac648401da07e1b7c3b5801d07a24d8a00ec453003902ae0558071184600bc2628c9702ca3e8c37b401d883e00720b2c0711846004c26692fd1869057e006844302be2fdc37080a70e22122c00985310a7606340b08c9682bf01c461184431fca2fda06dc5ef030502be1588e871a9901b68f383550a8a3f7c0af80db02a9004e0368013192a02bc630800d171a1bb455a85451a36) (ReplayFast.packedGroup 6 0x11c63c9093020a17941ad87cf1cc21c7a089c5350226151601d905c8227044c3398df68a6b3db42b2835b0a6a0a9479091fc8a6b146c339835b092e193c78d937320ba011c25e451b9eda19cc07d851b09b20a942b2856706b60404295cf250055146e1ad84970c9e3c8408093728a2f33141fc44cf995a32dc1d28c66897f133c75944598d6e0aac73a401d88b219ac95a801d0c1e14b2257cb6f0d1d120671f834088ff024c6f540db81b6082a238c0f90759117e832929888bb17bc55c445b8be2263222cc0950136183400e44558262143c7748cdf227240442f444158bb6437a192c0f906490ffe20a83ff121d114e3168451853a19e2218c6590821105648883790be2239a208cd410fc2433c46b867887ff17bc48843f9830617bc2f8820b06f223aa1fac8991cf50dae1b5914c87bf3c9c6a643dd8cb24562045c35b01150ce6070833887af125c7ae43d382e62f0a1e7c5671d7104a60b18128878b468c68443b5a64a4a5a1d8c0250ac50eb601b8a2283eb18240fa43598cde1c12191c66906b10b6e32e82da860319647138369037a0c020f3c2ff0416079c5a78f450ab20b14326867322da34a44498fc3080a41ca0f3c1e70643176c87f831d0cce19342ac8f451b7639ec72281a31fea086486b83dd1ebd079e0f38321053a060c1bc8671075a416c0de8959239a0c8a1d6c1830646256414e8183075a02142f8897e875b060c2fa85f724ee363c5544361853a19f21abc1bd01ce3f82190c183061b17c41bc899683cf060c15186bf06420a747448323061a06f482d81e70fba33bc2f8899912fe47244c943238be225ba190c2a30d7e060c7449024861b47344ac4301870a1b4a17fc20b03060de4177c5f112b50ae614e8dd484170bbc5538301041628fc17f82b915010bfe5748655041628fc14e86790fbe1d341778aa703ca27e48e682ff2119082e1778aa705ce082c180cfa515ed0bfe07381bd02be0c4a177c30115da0bbc5748a3f05fe060c07c89f9064217c418689908643140c7788ae2861b3e5c405918486030bbc1058af705fe060c2f88991069a3b8a17fca8115d20d8c18986fb01f227e2177c0f913f22ba418982ef05c22a02177c88f12010b861b186fa8573060c16282b915d20a7432a86790fba33bc1ae839b1e0217d457985f124e6264215cce79062505963cb87a102c90ade1a68ed2851b284c15b837905190ade2f78a0e851b0a344a54177863a3fd201cc6070cd200e40bb428d8be2284a13fc68b1a2509de335864f227a25f20a2c54520bd02e605c8a990be20de44ba40b9952e17bc54c406b96ba0d8c56a403f8d6a146c7b8827f00d649345578f370cda00fc9ba92cf0a361ad413b81450a2e02e4346830284ff146c34e42778a3611942358e96828b1ad413b863f25220514833427780d63964926427391ea254c07789a284cf3f44257406b84ce19b494e8f370c1a01aa133ce49032e05cc1338f370a3609cc2e7828908e240e41cb42739db618fc94881410d6a419c76d42718b8217140c142678a363c6428d8f7d0d39099615e909e83ab4bcc47c81d511f908fe7b184991d8e050c93441d983ee30da0eac3790789072e3768e150b11068e90485828333196c7ca418f92f627341b1898882cf16346cd41258c9a3c1a08ec68f0c760cfa081c0f913b503ce01d83c1029d011601d8d9c806f212c4268199140a04dc505848f008a279c0e589f3031e284c0d187df0fce1fa43cb87a10e021ee43b185bf0b52040c0b381b5006e141427484510a6900de0928123006e1bac37a86f901e606248598f89023906d60c592710a71059e0b381370332072c0d187df0f2e16fc1f68fc31b4e01144f989e706c23fec14681dd12a1040e0b381370332072c0d187df0f2e16fc1f68fc30f421d343f0804513e615640da89e714161934502884f020647ec73682af13b610b47bf8b4f03aa08420c7c1b51eee01140e589f302ce15644f38199140a04dc505848f0c9a213c6c4867b0fbe383c3cb87a106b616fc1f68fc3031e0844355842d13b61c3c27441038f461d3c08141778d6e193430381d91ee219a40bb41cb836a12dc0b341b5808a28944f38167036a072c1b1867113e5072e51281b502ce01140e589e703321934427823f13b60a743938dd50bea1f7c3f492771d7644843a6876304622d3c19781211aa227cc8ff81851a523f0c44881071f6d08fe5128167008a279c6b68cf30fbe17d43a682e0839704dc0b38199258a07742e883ed070a28747b786d50b7d01160b3834f0396011474a41cb869e059c3268a25036a1a3c2ac8199140a04dc505884f1ada1f7c3cb87a10b7e16a41f680e71f86063c2a3834f1bce05440908131025a39b424383ff085a066c7cd41b582ce156409b8a0b03322814509821d1ad904de74581b50876059c2ac87890c9a213c09b840507fa127c90884330eaa19bc2ae86491e12222a0dac1670d2a15643c48285109e072c4f981b513b608fc190860d1d1908fe0e581670d2a17d48d18a32839719c40b341b582ce15643c482310d2a17d46788d45144a454c4f34167942e059c50981b50306066450283f30cfa1f7c3cb8e910b7d06d650b829d01fd059e0da8199140a285c50e8f2b0fbe1f9c3cb87b902ce039c25986770b51059e0e58a1701fe287479587df0f421e5c2f9895102ce)) (q (ReplayFast.packedGroup 6 0x14098851c828706e418e805b00be016462a8143181906e6002814104860b14333864b00ae016c02c8f850bca474c0158043063a2f7419d84be828300140a380f9063a0b141a78345148a017c02c805d19462ff48a48143027e329c02e8c2700be328c02c8bfd0886050414684db100e05360778070828f0f14002412f863a3152040c5f110c10016002800900b603e40958081102e20440a39308825700240974081801202040028009029a1d7409588730526455c3ff414d80b601743a685f11d8a21ca095c3630255051e411881903121ff2095c05b00ba0cbc3a6875d23fe0e9c0c4812a8283262c6524005800a002409dc8350be22382095c7fd10020a4c40640e59c62163c71a4081904617c446040058012015c02d805d0102450400280e52162434482285df0bc6314409590950b9e30fc5ed805b00ba110c9bb8c4f189214cc43e882305262302095c39500ae028c0598bda81cb001404080090d66192c09580e519f6017402d8c4b17b6177c7039377187e31241d2812f903217c444140e58102002400286a902562f6c359864b00ae17a42b3868f00f607fc0a684c901c904ae8a086610c96016c02c82810bca178c67d8181255e3b8403a8bd917ce134485e902717c1001604086610012192c00285e321a233ec63e92ae800b020409786b30d2200243258089010e016402e812b09ea05ec002813b17823b7c85f8bd101aa1a3c2ef8559001e05046018be91fe21bf43d786050be217bc412412b80b20174858904502f20e5c18e8bfc81031acc004864b010204ac0a3800900b6017c02e8c4d050649ec02f805b00ba313400481471a6e06e40db8281188e181c62a84370c96016c02f891d0d0a31742c88c5e828f002404086b301f2192c02d805f00ba33ec0a38c4d18b24aec2f081ab1c0e4ddc6218c4118a60e9440c883b038a21fc2ed9088828f0024040812f8d66192c095c1470d1d0206330864b00be016402e8bff0e4602048588cfb000a1784891408180b2017c02e8bff0e46163473f4009846e017c095805900fe04bc16e8723027611a402e8bff06b61db41bc844b24b248cc60a825f18360a146a986630b16017c02c8bd50c96020404484db00122fec2d78fcf1dde428a12fc35b00fe017c02c812b05ba1db402e8bff2466305412f837908d2305c34985aa846f04bc16e807f02561c8c04f8cf506f2496426d908a825710d403f823717b6015c2aa8f5b23ee04ac21c91fc846f199423482dd025e178c868864b046e3a9418b8edf09ee36b218bc46921a20b74097807f00b6017c02c8be517ce2f7c34984db110e21dc45d88a706be39b443287a70ea62f7481a831710a108de23482dd0bc6434403f835b00ae016c02c933d201248cc2378be517ce05545ef869301ce47b411b446f86b6402499e809100fe015c0b7812b02ae00ac02581f888d311a40bd8175065911a6097807f0eda14bc23784690895163618e8c0c85bb01fc16e8057047a4d0c7b38bda85bb015c99d823d17b604b48fb412f89b604ba11bc8770b1a2142097c0f900fe0b74097835b00ae017c02c805d08763d8c11b844b17fe4ae45df42dd88761c8a12fc88311c20d8c43941d386b6098412f8eb71bca0b740e945bf9d7a08f41668343072209922d6c0f9107516ae2f788d08b5347ec41b45a7904a17c446445638ac620422ccc8170be221ca2c6c8292069160e7d2857f8afe23342f788dc8aff0de441885f111b9158e2f8884c8a6b062475343db87b6111493f8c7887b708f457c90d9202217aa1dec35b11b2379c5da4359857e1b22184c0a11df90a86223844f00f6073a13bc5ef0759096632784e0827b0f6c13b813d177a12ec26c81f980fe4a247d741af9b6634ec02a413d89b60f6c0a180fb0202018c11d835b0c9e1a3c66f84d90d7e04f41de830904b104f61ed80fb00c6040466f864f06b61a3c0a181131cb608ec24b86bf027a097c2f6810525560a8480581f90cde06bc1ac413d8476193c1ad868f0d7e0f6c09e81131b96412a295ce1100aa02cc0ab43db917e125c7408d1684ef136c26c823b06b6193c702423b86b613647d38535047601fc75b423b84ee0d6c26c8fa71e4a193c08983db08ca19ac24b810101f6050c2958bb90476041213bc35b09b23e9c792864f02260f6c232866b092e1cc413b80fb0a562ee4446427789b219ac07c8a87016a29fc862912f04ee1ac229ac35b09b23e9c792864f02260f6c232866b092e3b24740807f035e1a9c01584bb02aa038429a90be8a372fcc20e446581f244f21edcfa7047a136433584970c9e01f428781af21ee3c448fc43099bd2098a164c22906110b1e7d792591d9211946fa4113808e191416382c9022609660e785ed00ca00ac1fd9258839f019c75441138202044c02382c5002e0d6c03c871f21f21f3c8498edc82270d6c089803b20860152089c0470c8a0b1c164811306b6125c25e8155240609642f64113808e0b24163849700c600ac089817b23ae0f6c25e4113808e0b1c16484d9058a19141ad8cf525a22ed426d81cf09ea149c2f682592066055c0ca86be808f011c089851b1eda159c24b84bd009a14d624b84bd09b20d6c03f91cf117e1c945528da31e064c3422540478226146c26c867306b6125c3278f1b008e4dcc45f8ec9154a3c0a023c51b1eda125c25e835b1e36) (ReplayFast.packedGroup 6 0x35466f802b0962043417e439580ae016c02f805d189a17b406a8cde86d7015c2228fc305fa043485d42fd86d60012103c2b10c5e001402b8fe1040e0bf42229353021a0dae07f885c85fb017c02e8c7705a630a2103c05900ba2fac169800e821b001414e8057004a16142b38207090e07b421b85f50219037e0a3811d0e6e015c16b80e71fc2037c67583cf000a03fc2d340df823a1cdc004800505ae039c7f080570c9e0e8c33a805b00be12f417e82430056037c222836b06be0c9414e8a270bba317a1b5c05b00be04c462a40df80ae090c015805b00b2037c0988bdc81bf015c121802b0e6e002400282d701ce0a1432783a30cea0d7c61987230bca037c192435f80ae0c5e1218eaa85fb047439b800905ae039c25e8057050a193c1d1805900ba0c5c5fe8bdb069e04c422a8ecd05fa4dca18bc05700b6017c02e8445189a17b40988cde850b191c15782d701ce1b2c6039134828f00243f487630e6e015c11e850f1aea00240de82d905aa039c1578e7906ba0ea40c288be8287016c02f84ef115904763a6811d028e050c4348e19050a470c44e4143a06a050a142c147023a1fa43b1889b02861e8439b805b00be0a140de90a105a9051e08e87e90ec61e84002805b00be016402e8e6d028e0c5c09b88ad01f2097c11e80ff053a01fc7ad8c0104522ff209bc1bd06be03e409b435f9c3210ec3a687370f7e001416882d506a603fc3179259053a21c218bc05f00b61e847368237115a0a1407c81b8850b001400482d104be1cac07f42378e9a001402f80590876386407c835301fe01fc764829d183208a46064137800a21142f78136828f0de408e412f8be207440f1805f00b61e84736855900ae22d421d934b23763702095c81d0be2229201cc5a70072169c2f9823700be016c3d08e6d103e1d3481a83c5102d04763d0874d00b6017c07c82850be222942f887a100b6017c736811d1d1622d208ec8e100be016c3d08e6d0e9a00241d188b5078a04ba01cc5f3103900260958005023a002401c88c9186e0ae447080571e3d00e60958039023a001445a867d01f22134002805b00be0a741c28da710c206f486787350f3e10040a3412b800a047433d80050012196432a8657086e04ac13f80f92596214213fc0f9106d04ae0028657086e195432c8009025609fc432885306fa181c721427f825600240028657086e19540fb92cb10ed04ae02d805d206a1d443d2812b20c206f413f85ef000a195431580390012016c02f88d1115a3c6428184f084ff001432b8316825740d43a887a5000a196431580390103016c02f84ef10b100e6002827f0072218432c811d0cf500e6002811d0256001401c800904fe30dc08e8057093e19bc040905b0aae078c861855c81030204002412ba10e10da01cc005001209fc61b80f90cea00e442283ad106e20e409588510d6e3a242f8881082570d7c3a987fb06d617d434a4039800a002413f8c37023a00e4040cced10b900e613f8005001230dc08e812b0d6e3a240408659007221cc81a84110e9d00e608e8009000a19e42e08039086d0cbe2f8881482570014095843714de09c433c412b800a35b402d805d11a221dc095905a84ff00141b0811d80121f7c3a6811d04fe0cba1a9d03b1089097e3d0874d00b6017c0dc8353206a097a1a9c7a10e9a21a481a81b8865f001433a88c903b221cc81a847084ff03e413f87df0f2e1cdc1518349109a21846a680e7219e06f47e18fe107da432c45290011a1222d218bd05b086d09fe43980f90fbe1d3481a80370009097e736886a8373016c02f825e823b1f7c3a68009000a06e461b827f062e0de435b80f906a6211481a886f06fa08f408e43178fbe09fc0028c370fba33bc3a68057062e2174468865906be21bc11e832f06ba01fc291432f8d2e3c04197435f80b60174737432f8bea45fc21b431786f209fa16ec3b510d109fe02d8005186e1f7c3d0874d00be17c441288150ab209fc07c84b1050b204440e90351cda205c1e2881e84ff1f7c3d0873700b6017c0de827f103e0a1435b86bd106a3ad441142859092433c408427f8ab21a543c48285078a3bda12fc83f1cda21020dcc0090bde1f7c151874d01f2211481a81f710dd002644182dd04fe220c00283170fba33bc0dc888704be34d41ae87271e02002212fc3170fbe1d3412f41b9862e1f7c3a6827f01f23cec0dc4317800a0d8413fc5ad110609fc16ec5f1103109fe168827f06f221fa13fc00510aa1964441805b00be171c33c87df0e9a1e840dc825710f639b409e887884bf03e40dc423781f220420dcc83b206a219a0a3ce6d1149050e07c883e827703e4428412f80b601744398ec5110504ae0de9060800b00142bf40099c9e10da002c58309ba0014321812f01f2051c09581430012216c14688070276136c038413b80b6017c736906923110026004812b028e03e4097813b028722ac42c8841117620147ed80ef09b6226a0a0c2930b4904ee040814102750206040881482830da402d805f1d6a356c925413f81de3f6a097c64b000a0b1409f81410bca04bc19d831d097d04fe02f80590b1a0504002812f0676050c120812b00120d3c325805f027e1a3c13f831d197231a41d28cae825f016c02f812f028600141a781550372192c00282c50cce3e140a0824300ae01ec01541b98286))) (q (q (ReplayFast.packedGroup 6 0xda415887630e7e1b5c1d383a9219e34ac0568161065d114621b922506f22ac2225c34f1d9910de55985f113010f2e67290ce86eb39444a685f1006d095e1ba83cb04ad0ad615a8ffc882318dc3269300800b001471243eb800a2ec21dac0050e190e56002851286d700143d8435f800a4ada1a9c0050a210cc60028d96865f00146ee42fd800a3fe207bc00501ed0426002810885bb001424142d3800a3e1a161c0051e090ae600286c6802b001400a42b5800a1b0a142c0050d8109fe00286f0811b00140464277800a1b9a12fc0050dd5095e00286ee849f0014362424b800a1f3211fc0051b1908ee08984e0846f354c2358441268d081e8bf812683d74d4456b41b9930645d44d3419b8d22066a0bdc17902f642c20dac4dd036a296403e80f9125e282c0cd8b2b0d66198459281b9157a43948ad8b070e6e35341ab90ce8373066c595902b00f906d603e819b21ba2caa0cdc5ef00fa03e4505813709b62c1c1f9819b125e45ec8bb81c5056626b479d8a92833717bc07c8a0b14b20ac409b84db160e0fcc8bb892e826f04dc0c1415f9b9e282a0a3c9ad0be62caa09bc13706f2004403e4143812602548e2413b82be359c86a41378be2263a099c5ef135104be2f889ae825717c44af411d9b9a36d4515411b8bde03962f889a8811303e42f78a08810f41047b2904680fb2bac0448abf010e01f40de810d165e17cc2a289b080fb01f459d8089157e03e45068dcf14b60a7433e87df0e6e37340fb8a94811302245978379167217c44d8408980fa2cec2e580f9141a17cc4d888bd01fe248c4808a94810f01f459d80f9126228348738b088103017c7ff407d92622f34002866501f2283445c916709ba2afc593818909b62c24077805f0dfe1d743da811b22ae35740da8e831ad205ac13584790a29017e07790e080bb01741278253172101765bf824b1701016e63a8e63049e31ea02cc2b505a9011e68280bf1b2900e697b8039126d010e21d823f0266126438e83fb05863cbc77988e3036e1e2201cc3791279002e073815e801305947b487b51d45001600280390fbe0d8401c87df000a33b40058009008621748e1832e808703fc002400b90c200e43ef8ced00090026005800910e60014005800910a600e43ef86590cf216e443b85c70b8221bc21b85d109e5002601c87df0e86001400480430cb2497433c81ed0b72011c09d80f9230e21342e08436808f017400280090086016c83081bd00721f7c32c86790b723744145874324ba07b41d18675183d010e01c87df000a19f407c883700ba016c83081bd070a0bf2005c0390fbe00140218dd50016016c02e8009000a19546f080390eba378c30f88608017016c02e8009000a19546f080390fbe1d0c0058089010e49746e880e51ba9010e01c87df000a00244298dd50fea425c3ae91a90c3e21ca01cc0f90072010c0028059037a01f402f80811e760ae41628047114d020601c805f0086001400483a304ae020433d405f8e9a002402d805f023a16a441c411d80be010c3a68005206a33b4429405f80b206f403e803900861d3400282b900be40d443b823b10d1017e089883e80b3010c00280590e6e017c08e812b027a00e2095c83f219e215a040c7a1000a18ac32c8080823b00e40218737000a3cec15c845119ce214202cc0590e9a1cdc004805b0239017e01c807d025e04ac02f805b0f4239b425480390e6e097c0dc8f3b219e216202cc05908a104ae095807d007204be1bc81368257017c02d87a11cda12a40218737000a06e445d90cf0572216203ec05f00b61e8473684a90072010c00483a3000a04ac11b807d04be22ec15c8ee680fb04ac254803900fa08dc12f412b808607aa01cc043000a051c07c8207028600e4095812f0335081e00281bd040e0e14021867c840f051c01c41eb800a066e1c2867c828f03e40a380430e9a00140cd81eb102220b441290350b8e3cac40b8679086e19642af9103102907ae2f8884d038a23220cdc147028617c42f988c8828f010c39b80050ab212c40de80f9028617c4674884c8287010c39b80051022433c16a84531029047608e91fb206a09fa08ec839219e214a02cc74d0e6e016c02e862d06620b5441c404381f20164021856280b304f408e40578cea09da021c74d206a010c2cc804305a204743a68057037a01641a9810d88023f0a02cc0430e9a40d42f7887280af1d3481a800505a212a43d087370f7e016c02f82d905aa433c073862f0c62214c16e829d06a615ec1f6823f09de21aa021c147000a0b4408e873700b2017402181bd219e015c2018401090a07ac17e8445053a30041118bfc80af047439b8043037a0b6407386cb05aa18c402b8147097a3b1c24e8d290219037e21a819b0bcd010e08e81470e6e037c2018fc31ae2010c21d810d8f42016c02f810c80871cdc2018d710f42016c02f844d00863b1c086c1430be613bc40f40df80ae1cdc08e82850c9e037c0148027093610e42b283fb07d6132c67f40df80ae047400281470e9a40d43d087bf00b6017c02c80df0c5e18c4158810d048633ac1038fe126a60bf41f6829d11fe0d7c00782d30af62fc45eb8825115a178c19d85f109e22fd43ab8bee86bf015c086824326a6016c02f835f088a30741698c42840f015c086824321750436158862f00ae081c1ca836b17b6) (ReplayFast.packedGroup 6 0x5e41964183853e47dc308839e810b02140608e16810b0a7c15380db0d12060c6df852d0b76021410f8ba28307036c0608b990c761a3432581831732193431d8e7909cd060e3058a308183030408a809f012e036c31b863b0d12192c32782051e2e0c441148eff030205e48df84e10a960cb472340c181b618dc31a863b01820264050827d04f60b2400940c181b618dc31a868d0c9e19440c180c1040a007c051841b045616d20c1c0db0c9608140f382590d12060c2a541e78c9a193c70d86370c6a104c2db418381b6081431b86350c76132426291a71e2d036e06d864b0c9a17720bbcecb1f35036e326864b052e089c5d140858d1a3c6c98d4011802213740424011857a004406d40098a0e0022008c011041603e41448085030605dc57789fb15ba2b941fc915f01de1e5c6bf85f10f6a2a0c4c98f3b06362bfc29a8aa88277039c09d4177810a082c177856901f20b9c042817703ce20f2177c5570baa199c32586b31a5a0bbc97782f906450bbe2ea8d2d0cce0bd417b90b1098a3e2a008c20b05de004486e808485df021406d820b05de48340bb42ef81b615a410580f905ce0a240f389fa841702141868f5501b6082c0c185f106f225fa105c18305de0c2c2f7904f06f2082a177c2ef030617bc17f42ef861a02141778183062617c494f81bd062e03e44a2431798c6186c713430d81b60a2404281830be236ec4c9430b8512021407c86610d6615cc18589fb15522bbc1fc90e509b62b72185c0851dca0042144c28905df02140c185ef1b76082a144c1830be20c4c0c182ef051226642fb8999010a15a407c85db128a079c7b28c6285df0bbc04285f9041619948b342ef878e25fa144c08500221acc9a28289057b136c042428983060af417782bd010a00440c185db07f20a24185845a8513060c07c828886170ac407790411e510af60428dbb002109c66da83571f8d021604280da84c3123c2838e9a810b0f1c13882e70ab23d142b4808503ce09841b087df0e6e193402d866d096206f416a82af0b2d0216130818304e203e42ac894523860af45008085054627aa042c9e104c20d843ee8cef010a47242fa911f13f50b8e7e9832e857b016c0ee84b0851317c44a24271830617c4130856905fe196433d856901f20bfc3ef873704e206f40ee8e8484e31f74677855904c2050c2b482ff03063d1482d8fc309620ff402d83791332264c780928b06ba112c4b7426184c2060a132c4b10802078c0e88a471a5109862f7830d0415084658887d100b61db458941d786c21f7c39b83751b9a25da0a1c1e305bd015e07c8056825701d48a2815281870af42f181e080c70b2c9ad404d80f604b4098813500c60d3c0268d251bce11348a280c3057a09041c782e30c8a295a02dc05b23e901e60988063069e1154121833d061600aa039c0630262337c1a7864d0b0e11541fe831680c308f41a7806104c24cec15381db00e6436403385be80e708f41a7806104c2076c99d82a700c604aa030c34f00c201cc03c85bf025704c40968264823b15643268a4504860d3c8878131058a467c878866b01f20e343b480df014601d48a2922a81fb17c44b840f181e226842f98b1081e317bc3e8409388ba2af202dc0f900b60d6c00f809300b61ad4744801d0cea03f468080f10bba0c945d140f18d6a007407e8e8913ed024e79d8aaf007e050c355405b807e024c02d81d704220474095827101e2046a138c03f032f03e46a5412b807e016c1e48210823b00fc09540f1807e065c00e88b30cf21f7c39b811d0ad21fa43b187dd0e821d347e380f10be225cc1c989828423024c02d81d7003a03e401f88b3006e29640a38abd135a36d46768569032e070c3ef87dd0fd22a4c3a687410ec60e4a0ebc03f0d2204dc2dc85cd04e2172c5958b31032e13ca02dc0f91efa075c02d85cd0b82290449089fb1c3e0efa02dc6750126007419280f906fa0844032806126363c8c02d88128423024c0eb867d0fbe1e5c1ee80f906fa40041f68f7d1f8a00746c480e70fd6392414486b517e6147c3358f751d1a029c88c85591f860f94221821086fb19f43ef879707ba123c87781d70be2123c049831f11ca15641be43dd83ae39241ae80931efa0074228914f1d1e19e43ef87dd081e17c439b874112ba23b46a6811907b9075e724835d01263df400e80f91eee00dc0eb8451149a2c5c15882711af6249c7258e8e83af03e401b8f7703ae065c84d831e83af007407c80371eee19ec6c887df0fd21cdc3a6805f0ec60b541ff890911e6339448d41978c9a46d2049d079032e2abc7a286ab0126147c35a8f4517e63dea0cbc0f906c21f7c3d08737155e1ad401f837512ee386c3558d27012602540cb848900ea039c7ba81d7029e140c053842d024213b40a3445981ca051a207c0f924b50f262f8899a87273514672839324b90f1e2f88182877f3cf413885cd162d0e8652683878be225721bec7370f2e12ac84090ce80b731d402d840f180906562f888e4803b007435b83872591007635b83550d1e18d41d0837d118e0f241df819500390e861e38f4f003a065403a83a108b10f2635784750d590e861aa8bb325650c3e2f8830e86171fbc1d0417f9bf205fc18543c78a4e11aa1dfc35507920f1c1df8df888d71adc9b644698342092a229c361235d0cbe84b903d08c2)) (q (ReplayFast.packedGroup 6 0x391473d90f50ed2038c06c913e821b137402e40e580ba1a44044c5f103690216159823e80bb043402e814701f20174505819f157a04bc45b808506c224043ef8a930e6e0acc16a81bd02750216097805d021a03fc595405d8bde021408680f9033e2ae4504805d01122a4409d811a811301f403080e480bb043407c8a09115e067c55c8289025e37543ee87e919de046c02e8a91120209c202ec36300ba423a042c10d01f2067c09781bd0112171c2e68ab9010a04da044c1bd011204bc0868db50bde22bc52a83610fbe1cdc6e68a9112020392044c10d011102160978655053a171c52a8a0906d20214867410d833e0de4086820315790436007812f0ab2050c7a2837901f2057c0cb8a59141626b413f810d1f86016c7e4807d14ee2a4c1e7934e84ff04bc0af819714b20d843ef873701f2282c2ac81431e8a06f416c80e704fe2c1c077892e84ff07446758ebe832f003c0af812f0ab2050c7a28379032e09fc0de81d1054a016c67585f112be0d8433687df223a1922152c27f03a206f40af819700fa17c4007812f0ab2050c7a2837912be0a748e68973058a4d3a13fc12f0ab2050c7a28379070a416c0868fc307fa016c03e84530fba33bc2f889ab210647241ae844b12e5065e1bc819682bf04bc1bc80f904fe01f409b805b021a06f40af85cd0be236d44a4415f825e04340de815e84ff0b9c0978559028603e40cf836904fe282c218874f0ebe1fdc1d49097030a17d493b8ebb04624af4549834f1b9e06f47e18073088a054a13fc12f06f203e413f83011a9509fe097836921060de407c8293129226ac218905b0fee06f484b861f1b6909c61ad8a55033e2ae4030807d06b23f4c1978a08833f007403e827104fe0a9454882ad165603e4504812f03ce04bc6ea908d239a1f7c07381bd033d0ab613882a508b10aae0fa8355040a012467c902323b234f40a8837f1a050a962f982a50bde26b2152c2a5025e30dc13880f9022615b2152c12f186e0a7413f80f9003a01f4421886d0be6473441081bd1e3909fe13f82a5047a3d6a13fc271025e076422c427184e209fa153c251257909c61388289025e007403e8dd50fca1dfc3ef87370ce20a8c82485f1134e257c8678011037a11ec7e183ed08550a260f3812e84e304bc1518a5902ae04bc00e82a314b201f46ea82710fbe2c1c39b9189125d09fe07c8a0b2092352a13ec34f058a0e2c19f8fe324dd081e2fa85f7040d04ee09d88fa825f2cdc2f78b2d06f204ba13dc11b1359098e1f9801084b31f743f48cef0ec642e476b424981f23b6211fc7e90ec61f7c3a691ff1bc60fc453c422d815a08fa114c36319e615ac30d8ffa8027004c6ea421f92564a7c496420b9dea24aa101c5f1130507c602f87b483cf17340084157a51e0e1208fc0f913dd036e07c8a1a817b02b430187590f5e09fc169805105d5028607c89d6810b1cd439b8cef0eba270434b405d8caa0e6c84691cd0da617f401a82490fb5011e0568161047d004e32a85c10c4a185c7ca8ed713de28dc53d87f505621d347e587bb0655003e326864b01b6004c007864d0d1a192c01d84cd21c60a5c5d48ba30442021455a80bd02ad004e02380a100ba060c009402d805a047a009c00f21c6004c344864d0d1a192c327865100220a5c5d68b79172e2eac5d4826d08ae107c5d3908b1c2207ec5be865f0232032417e4183817e338202ec0a100b903060c083b7265902862628047801e18dc060818303ce028410b91bf008d079e344818301821934346864b17462ddc55a80bd0a2e12bc08c8b7a8307193432580db8bba162c112822d0436036a060c64d0c9603042ee822d043608942c5800f00262e0c5d28b7717422e7c5c9800d04da11840b580b108d1036e009803b17062e4c006856116cd030600786370c6a1a24325864f0c7203042d9841b262e13842a582031d19030606d8ecb088d017600786350c96086c208402d80be1bfa007c183005a0304009868d0c96193c32880bb044236cc02a803b008208b4131800f04e601742f1844c801f004c34682630c9a1a24325865f16d62db45b8800f0aee094c4df402d8182004c34686890c9e194402d8183030a088401681e71b6600ec116826316d22e5c5c4865f04a6082a0f3c64f00b61934328829d06ee2c5449c8a1b14d203bc08f87031b9100b62fa80c119e6060c11080bb002236cc02a803b003200b4020822d042e087c70b8e03186e07c42e685c503ce08a45c280bd084a2e1a114c01304522e545ba8b6d17160fbc1ca422984d608a46cf8b6084530684978871b0e2a3faa0f8c01316d22e5c5c48b8f03e22de210fc01305ce0a7497a420b91ee2694077895483cf193432792e083071a343278651008905e605f901481b719343278da48183193432780c1173e004406d842508462e6c6d28b9c81b7004c5c9864d0c96036c5d140c180262e4c326864b0182036e11285dd1706086c2c5800d0ac200ec5b340c181821bb45cd40c18c9619345d18297017e00440098421173a16bc8d9405d802601745b28b5f04922d8a05ec64b0c9e4cca050c64b0c9e138429d8638810b0044326864f1756107c5d3908b176e01047de401380260aac32583c104b200ec91b40138456021406d931b1c16004c05e82ac802718dc31a80a10025021606080db0d1202148d8818302e6) (ReplayFast.packedGroup 6 0x13642eb808d88024c9420380df04ca37b421c90090a1e4cdc0618f9a80e7047c02e80431f860fb42ac84b106f20e147e683a10236010c1c28559096200447e183ed023e01747e681370fce1ee43ee8cef0fbe1e843a6873701f219d403980711bb60eb4451808d1f8d01ce32a855905be12c47e183850ce2114484b8369207a17d4747850324ee3aec0c28231088211142a592bd1e961a2c07381531a9a01cc4f1411b80860e142ac84b11f860fb408f805d1f9a0de408d413780b637545ac8678823f010c2ac84b100b639ec3c4843b06f20f146e081b7093e003c7d8859d1e5d046e02d8efa817318b432a865905aa2772049c6550cb228f2021c0ff0086024c05c813d159102e605c813b0086024c008813d136626f44c28eea8173010c33a8247012602e424b866b023e3a04192824702360a5c2ee822f19c600ec654411f801e43dc5e5411b801e19ac24b8e3907ae4a8c89a82c08173046c2de811f008603e41b4813b02820ac409b90af1f823c543ee87e902321d0405c4141851a401c857413b89b2024a08fd101023704f404940b99f820ac432c82f10ec642bc67883691b063c4c8d4846104da0584056929304bd028623083b48127016c021809301b6010c04980a10086024c02d8675026e1fa43b180b9023646a407c894d05260eb208dc0430126047a05cc0430126047c021809300b604dc3f487630fba33bc3ef91a9212e42bc81e828b0bea0614281933d077a01740b289128127016c09b87dd0e821f7c39b80930236091c09d80b9149239c4228413b826e1fa43b187dd0e8233bc48388092032246481e82e3229646a413483ea8237016c04981370fbe1cdc3f487630236241c80c88f121b6246208dc05b026e1fa43b187dd0e821f7c39b80b9086e292442f8f570232353205cc05b026e017c3ef409380b6046a021c093021a010c05c411b94d224e470f8b1481730c7c00e8c37026e1f7c02f80f08087231461b81e5021a19d408d8011186e024c086804300ba04ec00e81370fce1ee43ee874119de1f7c3d0865905620bc40a080b90b7a023628388d3011902e639b90cf0e9a2d044d982a7017105060088c3701260434021805d027616c419382b10cb2007461b81370fba1d0417887e70f7233bc3ef87a10b7a0236283924b1f661354753837306e24a5423e835f011a1e1c384815b1d6a13ac249842e8277007461b81370fbe1cdc72e8d271f82017461b8a5d145a449428383490c620abc73941379ada2f4a021c12f003a3cc4021412f801e354208dc30f12c504360728675027a1382072c00f1a45024e00781e50022024c6918c37142e275c32c801d14360a343a480d98a06141c057ce9f00b9024e0f28c37129a17c450b408983520a1a040c6670d0d01f602e807d0ab2068c73d8f4508761a543c481ab26963a7423a86a11f3501f602e85d10d1615640d18e7b1e8a156c21d83cd21fe0d1c9a5830480bb017404080110112024c55e810d156e11ec0578abb0b86036435986830d0201f42fb8cc9199a156411b8e4481b3024c02e85db01b23e7c02e40d98102022448a805d0126136c228868501f227b4043c0ef010d02be044808101262af42e8820281270224040809281133e9402e408181f20044040805d0112282450584dd051a11ec0ea81890a721ef43b18fe906f22522044c249010302242f980d90a62039402e808109b602ba040c081025d03ae2e1801081b3022406c8081023604dc04480e500ba03ac26f8b2302822c92075c0e5011204dc06c805d01d62c842ea83f5164904be0978a58826f043406c808101ca02bc529412f8be2022208dc5f114b103662f9808981ca036408d812f027a02bc09b8089164a046c097813d01b2039405785ef026f020452a4089825e04f48cb80890312039408d812f027a02bc1d1835b1e4a03bc8c085ef1526240452c413385620da439c412f81b209ea08dc11b135a046c06c81328237003c02e86b91a01036602e84dd01b103ae26f805c81b315a404080e500ba0de426d80d881cb003c02e807d0d66066c07280eb1a0226a2075c0e50112017403e86b30cc2137426d811b134e43944cd408980ba03ac477808901d623bc02e812f233a0ffc09b81c511b60a4c497413781d623bc02e8081041624140de8897125d04be02e8bc7010224ac4828559015e176c91f40eb86f22f22057c2b106d202bc097892501d61d0c3ae87f510be34ac1d383a9207a09a428482fd095a03243ce40eb86d21cdc3a690cf1a9a04dc0de80eb02760e9c145825511de0d6c12d90c9047a0ffa09dc18b030e0ac43af875b0ec21d1467787b910be34ac84b929504ea0ae209bcd4d01d6433c01a81bd10060da432e82b100ba3e4c6ac83a90a16069c3af874510be0014248918f0ae2154c10f412f86d23f6c6ae80ef0eb633bc84b8ecf0c322c1a057c369115201c4494918901de1cd439b80af19de1d7484b903d074e0ea413a816108c202b41b540e58112017206cc95f133623bc09f89a681030174040838101c902060408b2b0102017406c8dbb1359020606c80e50102046e6dd805c810300444d383a300ba11ec47781b9082a269c040899a81cb036402e89a90eda01f406c89a901ca0b8454840e5915e240206cc5f100ba2cac2ed8b2b021a03941d1805d21fe0c840078b2b116e017433382c50ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x36e02d80130196439c6b2893e8197016c77d80ab019619c422840cb815615647a2814301b600dc0de8fc301963f24101403781b635b43ef8737015615640a18f450026134c16a82af01e200dc54640f1815615640a18f450be225c401bc0370405036e0098073037a373c1c3813a819702ac14e801324760f3c118908f1f5502ae07880ab002603bc18f40ab9ade004a01bc2432475004e07c805b0156004c01b80f906f235da055c01306f203e401b925b0026016c07c8037015601742ac8143002217347e683ed20f6450c7228fc301be3e6c1078223039e3a6402c40ab8026156405580c58bea3ec2055c01300b6010c28186d8808734347a4855902862ed4014924f0865004e02d80f90016244c06d884700260a3402183550156031402e8ed11ada1f9c3dc8168818b35b43f387b90fbe1e843cb80c4815703e41468d6d0fce1ee43ef87a10f2e0f1406540438016036c07c8675006e1afc0c5800b01f227bc11489e48027016c00580db01f200dc02189e501fe27bc1b185f104b202ac00940ff81f203941ba404380b603fc10a804281ff03e4005884700f20dd2065c26100b903167998507091e039c074405783360172024cec902be0d342aa823900923ebc0ad80c503f101261fd825e8017002c02481db01fe0734008829d06c21f7c02b81bd1f520fcc1f68fb901ce1cdc6e680cb0bde2a3443a9352819703fc05880488017002c07f81130091002e024805b2622032c008805701fe0d843ef87970e9a1cdc33a835b00fe002c0d4890121261afc2f7856f24f2466c2a083f3033a184a065c545009102c698e890080ef0d843ee8cef053a1c9c6be906d0bea01da024c5f3009200742f789cb0caa20ac417867501f20eb461b831906c21f943e287df0e9a1cdc3ee829d074608540ec89b512f24a9c6e68035038202c40f682810402081410c89c30a9a191431e83bb0b36497c2fa8601019a0f642f58efd050a093c21d872d0e52017414c82350a0e41b464f8ca706ba05fa058c03505ce003418a8e771c520484065835d06a647642a8926924be124c02e408589f20172024c5f30ad22b24042804909b2016a024c569016225dc04282e500b603fc1b087df0e6e0a7407c80b10bde394441792a722420acc07380491386399432b9003091a301c93a88f320de06246974049a24220bc02d84970091021607f83610ad203e405885ef03ae25dc7288085139502c62f783650be626d42b4831f020a017407f83610fd21d8c3f387b90e020a741738569064e2b247418f8322ae062429a80b104d63eb4720816d0a0a095a082c3651a1102de85d815080ef3b0402e400984e2041412d8077159a0024072835080130d441328b3f00ba2d5409e800880ef09c412282d104ca2d541d1834f016e0d4409e807700fe0cb40af81550a922c1213dd1351d79091654e82650746091437d835084cb09ec1328a9c84f703e450c83270209096e70c8350820b0d4454e82b3126e01fc082813d16263cb47948f8f00b9041649b80ef027a2c4a05bcb3f020a02dc1e2805d04b60ea43ae875b0f4233bc34d86990bea18ac86092d309d1096e59f8189126d077e7c8805c816f0d441d18691016e091203bcacd02622d44467807f02be1ad45aa80b7047a4cec2878207051601dc50c8bc504b647b40ef41f59ece242a082c5310a063bc45f6400980122c4a05bc35d06d234d45334077847a233c1d38f950eba18b432e90c10e6e0b54533807703ea06f41628d35016e0412138c0f9143109960308b28846f013411b425f880618ca03bc1f51a6a4cec03b838a84b70d343bb424986b648aa03cc07f047a31e499d89010a1e076c14f9135056d002e6e68d27037a002a01fc03f00b9003e0078078848f003c729423f801e119211bc00f08a908be00783028377003c0dd421f801e4dca10ec00f20e1082e0078e0e8407003c9a741c5801e0eba0dcc00f123906d600790728357003c95241a9801e34020d3c00f23bd067e007916c8337003c7b54197801e474a0c5c00f1dd1061e00790be82bf003c749415b801e150a0a3c00f0b3d04de0078d0a823f003c34740ed801e1922074c4eb222214da049ce831591016608d805b00e606f407c8675002201642e6811f07590166049811b00e606f407c80430ad2004409b81470cfa1f7c39b8dcd03ba056c0748349219601646e7890281d3373c51440598cfa1f7c39b8d7901d203b43f2877f00e211ec215842900a60f441fb876700b20a120adc67d0fbe1cdc02d80b921da36d40ca414780b606f408fd1bd023d04ee6e78a4c826f010c07c80730236077433a83ad24b6010c03981d103c6004407c80930cea0eb433e8f450ab204dc3388655051a08743a4805d0a06393209bc04300e6077433a80f9075a046c02d8d76812701cc02181dd0cea046c270811b00e606f407c8011026e173408d805b00e606f407c813b08a2024c2f887c1128504ee08d805b0cfa1f7c39b80f90be204ec4d288f712aa46244b5414187da3f3209dc11b0cfa01cc0de80430be21f7467780f9027605044ae89411af203bc47241419b6a3f4c2eb894e8277195433a811b00b601cc0de85f1064a03e40a0920706d24b9c8dc8e55027505064ae894121da239209dccb30cfa0e9412c41378cea0eb4786811f9b9e41dc52680ef1211046e02180c3a1be) (ReplayFast.packedGroup 6 0x32c032800f0172141c047809901d2019c0908eaf1ac1026602481011e16023204bc04900c1022e0458067011f062c00786be8117062c00786bf0092022c05385f10195022e024800f048e07dc11d8065011600dc02c91790071022e024823b011617c4074408b80ca048478787a30f32457c01c4065826a0192033c34f00ce022c01d815281170d3c08f8435013e43341dc83411dda191c320864504a6179c23a84d680cf003c078834f2622022c0a98067088601d41a78063088a06c416682a080cf003c078834f2622022c0a88d9302a601d4007931101e2028c0d8837b0c8a0b3489a8f9b031e041a032c00f00ca019c04780970132026c6b581f3025e4cc2032c34f023e02c407d806300ca047432381bf06820d1401582832551047629e805c81f7073c0ec81f281630d3c08f800f01e202c40ec81f303da11d47c640f1869e09041a283430c8a4c1a058c065069e018c05881511b2644d40158345002606fc0f685e5098e065a058c6bf011706443d540658382075c0f6404da2d235cc2c3400f8cd6022c024810d0202062c00786a30d4a49dc75d82431b0a0192007c4b7069e1564058919f06820cfc120824301ca037c2c380a3009a01d400740b1859602c4072c3fd080a44a2058c2cb059a12dc1a785590b0e0a84058833d046d02c61a7820b0ab2037c095848a80cb19ac1a7824100ca03e42f185e50d620e4419b80ed086a028c095807509720552049c0490201022e04582c500923db42ac8100811701245228241023a0402030c12701d10126030816d01ca01240968131012600740d480b11ad646b43f6808a812705b40728093009204c40968d6b069e08f419f92bf0c8e191416281a926860ccc1ed90f726a647dc7d040939cf205b402482c5026a04840728d6b01f61e8c3fb81f5052a10b42fa8e6d0126114484b80f081f7350415f8105055e431c199404982da03946b5834f038a095c398834f00fe0cb4024813702aa06b407d913a84af05b40728d6b069e01fc19680f9026e0554853844f22d209ea0e2c6471d79022e045909e82db08f403f818b1eb61afc0e2816c83e704d40f9406b8d2201cc03580f901fa1bec1d64253813e025404d846c849f130c02e4247817217c4050424580ee17c4039423b81f2041211ccc0f1962094c641423598720464635413d827a0402114c0f913e1088e2f889648023109c008421f8852004210ac42b002108462068010841f107c008420788fa0042102c4210021080623d801083ff172400841fd89c614ba0fcc4e319e9017627d805c83e713f402e41ed89fe01720f3c50100b9076e21d805c83b310f402e41d7887e01720e7c51900b90736292805c839714a402e4135826a01720e0c4a500b906fe253805c8377127c02e41b1869212020bfc1b102fd06ce26e845e805f00c4017419d84222c52005c34f0015066e1a79146831f126c20c4005809e00120bfc1fd036505b64638522820b0eb408281698bde0de4004415f817e072a0abc0f9035610220a1c24706510506293805c80170b341c140098016002209dc00b040d049e0058cd28073002c01c406b801601aa08dc00b04e5044e005818e821f002c093410d8016237a082c00b20b10406005835081ff002c98f40fd80162b52078c00b149d03a600589a281b7002c4e440cb801626da062c00b131102e600589cc8157002c41940a780162d1a050c00b16b9024e0058b1e80ef002c4bd407380162a8a02dc00b12d101660058a7080af002c4a9403780162c6a00ec33b2159004e686805c8017004c08d86730026016425a801300b2046c33a800b04764b4425d8547117d002e009811b0376015c26c801300b20fec2018037003a47e400585a1006e0074009811b06c21fa43b180f903ae2b2412a9157063d002e01b801d0016004c08d83610fce1ee400889bd136611ec049831e80b3004c08d813d1fba125c339810101f649140dd821f058a07fa02bc0370016209c2f888ca806f004c785808d09b2004a00ec01d002607dc08d401d8026007402c803706aa002c02d810d01f2015c1b087df0e6e0c6414e867503ae0dd44bb85a12242349c07382ab1cca177466185bd00a6004c00883610fbe1cdc693803501ce1f9c3dc87a1053a002c0f980771cd201741b7836d1bb6141c26a89bd169603a423e81bf08161254198405b8546016202bcf11006f085402c401380260de401b40138016004c05389348027004c87380130016043c5884043815a09b40504037806e0b9c0394037815600dc1c281e303a206f4021805b053a15642dd801300ae01c4528865501720b54318867b0fba0aa46778daf00b902e601b829d00b6371c5284057815600dc6d383ed00ae1cf439f879b0fd238aa02bc0ab006e0e140de8da707da016c14e801301f202e416a8631166900de02c83610fbe1cdc05580130ab23d140a180c501563d142ac80371f860fb47e48fcd00ad00de02d8efb008601c405585591e8a0a8c03b8143086e0d741b18037037a3f0c1fe80cb089603f2065c44b151901ce03981bd1b9e004a021c0db01e237543ef8737019602ac009804300ba03fc0a08fc281ff01642ac81431e8a03160de81d105aa0abc10140438156016c06285030085031606d80f1015615640628d3281e302ac06d80cb0026079c0ab8385037a1954876829d1211)) (q (ReplayFast.packedGroup 6 0xde00e80f9006e05c4776807b099a010466a4037803a03e4052803700ae01ec72d8eed012203ca02bc4c919b100de001850700dd007602d8003003a1a4417d817d07320d3c031401d8012029407c8013006e0074001831d00b60d74348839913aa02c409a401d80b60754348801d0006015c0c4803b0442089c12e89430576046403440578012016c0908691000614e43da87a11e1e04d402b403780b6002400980f9014a14c4348800303aa02a401b81bb00ba29fc1a78057863a0e6201bc5310d22141c01b80568153016c0048003063a3d0202bc05b185e30f408c90b518e1004e004805b00ae039c07c80a50a621a4400190a7063a02dc1cc91b91e8204d41a78d6b0152364c8be92c30182004a02bc00900060c7407c8d4901f2015c03d8003014a039c05b806f1876316c0b180cf02521c1c37c81110cba1f6428181bb00b9015e02b8002816f355c4ea80770163197484e40a980b63872052c0f9014e0a3203dc05b139e274203bc05b08a20da44ea406f80120c7472d84c9049d010600480030d0a336c1028e1119a100f602d88888067016c00485f11b7623a2018c44f00822a22001c06d1c220024635803101f2000c0ea806d07da00ec0208c0f1e96053c71d8f9f024232c42dc8225042a320c0f4877b258249ac1ff4031806203e401984c1007a01b6227807b0a4100f60fd8bcf01ae0492019c03101f200cc04a83c08067107401390a6806303e46608053007a00c465f803b1b6600bc1e082250456303c10d8c6b187202946418239196200cc006815d04d21584108806e806307ec0188bce807b002402d800301f234b46648205007a0f0465f81fb01aa06bc345834f21a614fc84a8cba8063002433f857d032d000e00480f90006009c0188f9f0d160112018c00901f2000c03b8235185600f471d8cb10076303c1e080a5012a009c94d80d70946031c85384dd1872013c10d822500da051c0068c83197e33040d0856104d200c41e8821102120ad203bc00901f2000c635802f1856009c33284dd00c200ec0c48c0f1e961a1c10d8225045601dc006402f81a6009c94d40038012137401d800900b6303c9508c39009e4a640b98cbb02ea331c11980bb245e414c62b8159036602c4006821b041a084c6648c83196202a4390802f04d6000c36d8ccb194a09dc30a85af0bc63372058c05b254230e494c8173197608cc05d922f20a6315c06781590162385464140b185d23e643e3409380e2024c14640ad969224342f88379137102ae1008ece814f137400440a3863a0022050c0d91f25027e2f7819c813706ac69c4099a212002204bc5030a0e0132049c0611e51023e2ed8008811b2edc1d8408b817e4a2203bcc830fae32c2039c507037501ae100847280cf002433285030a0e135c765808480c30534146405b9f4a002202cc13524dd00b6077802c80af0024024c683031500fe2ec8009804e002201cc5030025003e2168d4703b5002600481e500710026004800f020200fc050804900d500e60078101021a15b201bc18103f9003e01c84b70012015c1bc800f006e091c33880a700b6141c0309075085a435c7e183ed20021e54677805880c31e943fc8059a3e60a8c02c405b8ab2076c0578e2f1b820d9c0db8064807308ec00480fd0012015c1bc805b0072091a02dc37906c6036c02d825504a2019c6f1405b9a9e093446d4057801e01ca01fc0f900720412004c0090a621382004c5f1001e05a4065812f01f2041401c85f1018a01dc2f78009048e00fc3a787531a821fec6e691c9037a015a01fc5f10226091c06280770bde00242ac8e2924ce08c42f6813b03b6048c01f8247046204ec2f88113018a448403b85ef001203fc02d8061021e2d3c92740618ab208c42f6843524ee17c42c5865b0fe606647108219210a02b418a828f037a36845fc84451f8500fe2ac82310bda10b415985f1062e0b6c84b91171f9602b43fc862726720694286821108c500e627086b5007206a403086b50352062c12280ef1afe00fa033cd671c5101960dd812480c7347406e8116809b04d402e404b83b6111a014c2b10cba3562013c4db018604f2007c00f025e012c045400f805217c4238800f012600a402685f100b2012c04b931100ca018c0128019004e066c07383de80c715641a7881b011e175c21c83fd013d015e82d810e809b0d3c1628057001e4c44049855900c60134101405780ce0b140cf805680cf156404940578126003c98881f7069e04c4047404b8126012c0de800f26224742025c0f901260124007931100ca00a42f88247020a1004025812f03ee019c053808d00b2048409685070766433c03a873520361132025c719001e136435f40298092015c014804b026202641a780ab0202023e2ac8d290b0e1014015913502fe090c8984057811e0d3c10540298052012c098812d00920264047834f0156082c650850f2336007415080e50201012e047834f03163b0c1a780490156023c031818b0136082c69f80f90132015c0c98149026e429c2278f61009609f498a4057869e0124047820b00ae159421c81010ab60ff42eb809f81be3e6a02bc34f1b260124055806300560194024834f0156023c031818b013603a407c811b00ae0f7c0808b4f00b5026e0ad85471bda441c05b4099825e023e04780490196080406d408f8092) (ReplayFast.packedGroup 6 0x1cdc3a2876305ae498c42f40038442000a022c0b70005010e02e8002807f000c02e8145023e052c092402f8242343c09a402393b603141b48a248033028c001400d800617bc2f9869101f2028c4b3886313b602e41708079145d002609991850fc6318c7138161009e010a001c00901fe023c0068003004e002400c8d39023a0f84117400d80460024053815500320034017834b004e02cc018402f8012006407f821b060d008e04a90050005005e0a8813d03f100360018017004600340138408801b02640044003801203fc07e8019262e000c179821b099a00bc18383e303c20d2a001c00901fe0894115803b0006086c00640038012029c07a8003008a083c01f4045814e31fc0448caa807f00641738cad19021f4c605402f801203fc06785a3098a041a004c0a7005e009c01f803b0032002479f812c805f006407c8027005e00ec112930500121a2c6ce402f80ce1914037802f045600ec03480190436023c00692610e160454087814f008a0d3c08b80dd200a11fc0248063000500be00c80fb01f200bc7a6406f8076009c00c80f900121a2c817812c80cf00ec013801901f2021474c929b00f6009c01d808f00de00ec00c8085001a009c07c8e99253608ac0478069009232b4655820f0116000a024c03b004e02246408c7f041e000c05f817900ce0b1c024408984d200ec00c82e71faa1c6c36e8721181630241078a9f000605e46094085843600ec013801901f200240d3929b025901a603484cd00320f9c930841d012a00ec1e0821b00f704b4004406982ee025420b803b200a1122033c01907a60402031ccab041e32b2024cf4b031600c4184848a8033029c00c8e5b01f2043c0178138808b043c01380f9008900f60df8084803300f400c905b00d1006601e808f0032057c001401980f600f4047801901fe029c06080890092019c1008062809300f4047801901ee02c401380e501f202e402480c480f700f40f181bd011e006407b80b10d16009c072808d014e03e42ab911b07da3c440ab821d032e0094157807b00060224049820122f60312044c0c70402032203dd3370169006601e801920b60744047812b0aae16040d1868b014e042410e815701ae14aa00cc03d014e03e400c802700d206f40ee808900f624ec58b8a6b143a04fc5a1407b8112029c11180f906d20c5c146813700f6358a044c03d011e03fc4e3407d80be1d74036c7b500ab455c3138e82803300f404780a70ab63c440ab801900d203fc01d8055041a4c3c810816680d300f40478027011a16248b791a50411019e01e808f01fe17dc0758ccd20420de42ac8089024646ca024c0ef07be01f201ec03d01d20c7a01ec0a700d22ebc034803d0092009c03680f90312019c29b87b50f2e02740358a4b14c6026c4ec409d81f229344ed8a650137098c7ce4069807a0124036865d06d201a40c48067116101a605380e90b4100f605380d3009201b4033803d01aa17cc07480a8807b01ac01e4049804e012409e8049028e01a4024812f0006041407c80ff01e201b4115809b047e033c071809d02620f02067c0fd0a35027607f803b0456000c071813100aa033c00c809d0285033e23380ce81c7133c10780e2828707e40a7412f814e03d40244105809201b407e80f101f206ec0a08105020e135c7658be30372050c0f382cb067103d60c18179020d01d637980f480934be40348075014e02b40978b530402009c024819c825f335c074c027014e03e4074807f01da0496708844e80eb03e41c4406980d204bc092406d804e03cc01f80b1014e03e40ac847700da01d46c08bcf025901b6802847700d90566053800301e600fc058868b01f204ec02240ed827603a603f8bbf04920b1a039c1f11ad1019e039806680df1bb4018406980d217bc03740cb8bde032a071ccb519560e9463240c18182080407440d3814a17bc069407b851a080450e402581c60384076402180f627a4061401b804a008400d8cdf048617a2046c08f03a202320abc08f1035055605f848a810304f40ab405b80b608a203cc05b00f10026040800882a74674004415182f600220a6c05b03d5052602d81d2828f016c0d98008828b016c0a2413d8c86002209dc05b20bd04de02d83c28263016c84a412f8eda0022096c05b202d04ae13780088253016c803412780b6473a092c05b1591048e02d8278823b3be4004411b80b636f208bc05b0669044e02d8a3482234954004410f80b64a82086c05b2531042602d8f24816b016c05a4107a1a20022082d0b10011040602d8da281ff34b400440fd8d66002207dc667001103de332800881e7198c00440f18cc20022074c05b1585039602d845081bf016c44240dd80b60e7206dc05b0731035602d8aca81a7016c56040cf80b60e5a065c05b1231032602d891a818f016c48b40c580b627ca061c05b13e9030602d8ad08177016c51b40b980b628e205bc685001102c634380088153016c4c340a580b62b12048c05b147901be02d8ad680d3016c567406380b62b1a02ec6830011015e02d8a7c809307c474140418bde17c4524803786f2257200ec00900060c74009c00901f2000c009804900f5004e01b801d002603e40528c2d1876075402d804f019214c4001811918da38441108217253233446438c9d02ea05bc0d080f719b2316c38385070251))) (q (q (ReplayFast.packedGroup 6 0x6240018b1d037a080429c87bd0ec60ccc7f489a48023009c002800701de039405380610312000c0068a5105622c7439c81bd1cf6027a006c027000e001407780e5001a004452682b10092425c32e8d5f00021184009885f05da046408582750266029c0d080610496081c6b14013804e001400380ef01ca1d143af8d5d014e0182008c027001a001c00280ef01ca029c01380ab00c100360138007000a03bc072800302260da45268153004e03bc072801b00c1001e00180070032008c0138011014e0a3400180070032005c010800501ce080429c87b50f7a1d8c006802f002604ec7f3400d86ba008400b80c31fd225540b2800c8023029c1468003000e006400b80050042039c0c2818903be030c1468507018a0804035916b00b60fb4131911b0251001e053803f051a00541738003000e00440c48c6f0086062c06d4011851a031406182010cba03643ec4007804e0a3400a82e7000616ec0038189018a030c10080eb03fe1974009813702524274008881a800f009c146801500060014073803b029e04840038a25140a0314017874b13cd001e0028015051a000c07382010a721ecc677801d01d6016c5108007212d0076001828d040214e43d98cef003a358c061401d81e60a3432e924b0d2e077c2fa88bf199d0056001801d0032276c4ee85f11282009c1468201002a004a00ec111003225042f889da802f009c03b8a06801b009c1a68059026a191c166804d22fa072c08640078c3e1874003400581d2003400b80f9000a063200bc00501f200342f787ca800b03e40068005002e029c013828d0402062474187b50f7a1e5c3b18fe9128e41042594017804e003400180050186029c146820102be0072008c1bf00ca446c070844103d9001607c80a7000600341468a25018a00640028102801b009c01280e5002e004400c800d010e02ea012c027002e00a40c49181004a004400c8a4d145e01cc6aa81bb012d00a601280a70022006452f4025814e009400885f10bde006452e837912c10096008801b804e006400d875d00be010200dc027031200647f4801b006e485200dc05f00d9005e01380110006029c00b801914a229cc03e8a60802f004400180190121005601380ec8023029c013801101ca0ac41ef8f2907da076c057804b039a44b2008c027002200547ed80a700e1005601380030022353439b875d0e7a1ee458e80a700aa01c2008cd4d0e7a1e6c79987370eba1cd467782b11e52000c0538263002a02b484b83692172004200ac1890059004609f903d11862cf401c881a8007009c001801901e200440a392490102023400a80170ab2061a00bc027000600440a3924901fa00640788081031603e4744808d0c8a0b3c06b814f088a370200ac0a701f2128425184b9024e00aa008c01102a2006407e80f1028204d408d40118006005c01380f1211615640124003814e03d40018589004e00ec018400783120eac74140018032004400085f7011e001a008c011000200642fb8103121217d475d8e7b1c8a06f41f6840103b6293424780ef04cd004600080190bee001e0068a64800303e400380010bee0312003c00101f20754053828d000b062405040018022001c2fb86910bea005400885f700021fd405380a501b2357a000c011003600042fb8005004e0392002c73705620b540e3865b0a9e1f546a681ef091e00146a18503015d001601480d101de124400280a702ba40c4052402981a205ac01380e501de12440024011803616542c78051000e00042ff85f70c02196c1b4804710be014c3ae875f0e6e1df486785790021006e0038001056217fc2fb8601003634ac2ba80288037001c15885f70d2217d40538015014a0364874401586ba02a414a814c800f17cc000c5f70002035404780010bee17d493b8231000e1cd46dc92bd00ae006c2ac8ebb01be0fa40d180f70369001e86781bd011e39ea000c001011e001c15887351a821d0402e8d2a800f3d94867400180020ac432d8007009e01442c981ef0b1e165401a885f00ba35043be8781219e35340e180631f2e00540b580d11fde001437b849100e900567cb8503219e070c068848d2312013424980150ede0fdc00840638002013c02e8d412215017632d86010bfe00040288593006a217c2ca858f06d20ac42fb875f0fee0ea41d3903d02c20a4412a82d50e761cd43bf86cf01a20ae46ae82dd043d00d61b48034809f0da41588d2b006b1d0c3a287370ebe436a003c001056217dc01a8d2b000e2a6a01ac369056217fc300865b0b26013c3a7874d1a821d143ae885f0752374c01a404f8cb618042ff800100a2164c02785f7054e2a6a027c2b105aa04cc3f191851c4e1cd40b082911b721b3c06882b903120dac272848f1b86009c545403586d20ac43a7874d1a821e043ae8d4d019a0ea417e83a6800f1d0c3a287370e9a1d7c1e540018bee000406a83790151000615885f70c02196c1b48035009e0004003808305e21f8c3a281c90ebe1c5c14d83a6806b17dc1b482b10bfe180432d80471a56217c2c981ef0b1e1654029875d0ebe1cdc3ea877d05ae433c066803503921c4c16183d50021014e1d483a702ba08b2023c6d70e8a1fec3af86990752011c1d340298a9e0ac41b4865b00520bb487481610e8e1d143e2875f0b360e9c029822c80930ac43fa87f70ff6) (ReplayFast.packedGroup 3 0x6f48c285031c8a0fb440d8881001e00f2006c00100060014005c00b06f23592005c0070002001407c81d5001600640ca8f65062d002e1bc8000800f000400280330191000600280010196009c003800101f200140ea8003001a0d6c03f801f0bde24e417083ff047a002c2878148801b001418f4007800a044418f40018006001407c81d5127e000400c89088003032400080e7063e00fc45f400186d2353439a873719de1d043ae9097207a217c1d383a900021184136816b0179001607c8019004e001400380ef000600345288b1d01ca029c03080110226004c867873d0e6e1ee43ae80548027009c00280ef01ca)) (q (ReplayFast.packedGroup 1 0x40058005001a000c49f853101f207540038001003224247b28008801b00640138005001a24cc4078927000624fc003800101f2075448483691cf6) (ReplayFast.packedGroup 0 0x2280050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27525 : (runProg 6 (evenMask 217) (s27525,get4 s27525 0) p27525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h78 h84 h100 h102 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3999 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z948 84),(R Z5362 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1755 102),Z6980,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2843⟩,⟨⟨(R u7 Z302 7),Z4451,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5526 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u38 38),(R Z7524 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u78 Z484 78),(R Z4800 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1378,(R (R Z5705 u100 100) u120 120),Z1378,Z1378⟩,(R Z2347 u125 125),Z3437⟩,⟨⟨(R u71 Z751 71),Z5237,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,Z6358,Z1585,Z1585⟩,(R Z2607 u118 118),Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1010 68) 84),Z5411,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨Z1821,Z7084,Z1821,Z1821⟩,Z2888⟩,⟨⟨(R u71 Z332 71),Z4571,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5579,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7641,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3245⟩,⟨⟨Z599,(R (R Z4844 u76 76) u100 100),Z599,Z599⟩,⟨(R u84 Z1435 84),Z5817,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2435,Z3505⟩,⟨⟨(R u1 Z814 1),(R Z5274 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1605,(R Z6558 u28 28),Z1605,Z1605⟩,Z2644,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4283,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5449 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u102 Z1951 102),Z7301,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z368 71),(R Z4663 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),Z5632,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7749 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3317⟩,⟨⟨(R u78 Z681 78),Z5193,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1496 u125 125),Z5842,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2488,Z3572⟩,⟨⟨Z873,Z5302,Z873,Z873⟩,⟨Z1652,Z6893,Z1652,Z1652⟩,Z2671,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4359 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u118 118),Z5493,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1997 7),(R Z7413 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z430 65),(R Z4727 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R Z5670 u100 100),Z1337,Z1337⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7834,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3376⟩,⟨⟨(R u7 Z714 7),Z5215,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1555,Z6050,Z1555,Z1555⟩,(R u121 Z2547 121),Z3618⟩,⟨⟨(R u84 Z905 84),(R Z5328 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),Z6925,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2758 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4025 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z969 u67 67),Z5391,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1762 u100 100),(R Z6993 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z310 7),(R Z4483 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R Z5531 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2071 102),(R Z7568 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u126 Z3200 126)⟩,⟨⟨Z496,(R (R Z4810 u76 76) u120 120),Z496,Z496⟩,⟨Z1389,Z5767,Z1389,Z1389⟩,Z2409,Z3446⟩,⟨⟨Z777,Z5245,Z777,Z777⟩,⟨Z1590,Z6394,Z1590,Z1590⟩,(R Z2612 u118 118),Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4235,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1014 84),Z5421,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1843 u4 4) u44 44),Z7112,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,Z2897⟩,⟨⟨(R u7 Z337 7),Z4621,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z5593 u100 100),Z1222,Z1222⟩,⟨Z2136,(R Z7650 u28 28),Z2136,Z2136⟩,Z3257⟩,⟨⟨(R Z621 u14 14),(R Z4876 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1461,Z5823,Z1461,Z1461⟩,(R u107 Z2440 107),Z3521⟩,⟨⟨(R u65 Z840 65),Z5286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6646,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2652,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5467,Z1077,Z1077⟩,⟨(R (R u102 Z1973 102) u118 118),Z7332,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z389 1),(R Z4683 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5638,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7761 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3323⟩,⟨⟨(R u78 Z689 78),Z5200,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1530 126),(R Z5851 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2500,Z3579⟩,⟨⟨(R Z887 u20 20),(R Z5310 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1656,Z6898,Z1656,Z1656⟩,Z2678,Z3800⟩⟩,⟨⟨⟨Z247,Z4383,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5498,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z7447 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3055 121)⟩,⟨⟨Z443,(R Z4771 u76 76),Z443,Z443⟩,⟨Z1358,(R Z5685 u100 100),Z1358,Z1358⟩,(R (R Z2316 u46 46) u61 61),Z3384⟩,⟨⟨(R u7 Z722 7),Z5220,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,Z6094,Z1560,Z1560⟩,Z2560,Z3633⟩,⟨⟨Z910,Z5339,Z910,Z910⟩,⟨(R u65 Z1704 65),Z6934,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4191,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5398,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,(R Z6999 u28 28),Z1788,Z1788⟩,Z2868⟩,⟨⟨(R u71 Z320 71),(R Z4495 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,Z5560,Z1196,Z1196⟩,⟨(R u57 Z2091 57),(R Z7590 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3211⟩,⟨⟨(R Z519 u43 43),(R (R Z4823 u76 76) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,(R Z5776 u120 120),Z1393,Z1393⟩,(R Z2423 u43 43),Z3472⟩,⟨⟨(R u78 Z787 78),(R Z5252 u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1595,Z6450,Z1595,Z1595⟩,Z2623,Z3692⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4247,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z5429,Z1023,Z1023⟩,⟨(R Z1897 u53 53),Z7203,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z344 7),Z4631,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5611,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7692 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u78 Z631 78),(R Z4882 u76 76),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5829 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2454,Z3547⟩,⟨⟨(R u65 Z849 65),Z5291,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1635,Z6885,Z1635,Z1635⟩,Z2660,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4311,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1083 54),Z5472,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1981 7),Z7340,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z402 1),Z4691,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1288,(R Z5644 u120 120),Z1288,Z1288⟩,⟨(R u107 Z2226 107),Z7771,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3328⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5205 u120 120),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 Z1539 126),(R Z5860 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2515 57),Z3595⟩,⟨⟨(R u84 Z894 84),Z5314,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1663 1),Z6905,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u20 20),Z3830⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),Z4403,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1145 7),(R Z5506 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z7480,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z460,(R Z4778 u76 76),Z460,Z460⟩,⟨(R Z1365 u28 28),(R (R Z5690 u100 100) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2321 u61 61),Z3390⟩,⟨⟨(R u71 Z736 71),Z5225,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1571,Z6138,Z1571,Z1571⟩,(R u54 Z2567 54),Z3642⟩,⟨⟨(R Z938 u20 20),Z5347,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1720,Z6953,Z1720,Z1720⟩,(R u62 (R u54 Z2787 54) 62),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1005 84),Z5406,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u107 Z1805 107),Z7025,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u54 Z2881 54)⟩,⟨⟨(R u71 Z325 71),(R (R Z4504 u100 100) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1204 u20 20),(R Z5569 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7595 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z547,(R Z4832 u76 76),Z547,Z547⟩,⟨(R u84 Z1425 84),Z5781,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2429,Z3498⟩,⟨⟨(R u78 Z800 78),(R Z5257 u100 100),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1601,(R Z6534 u28 28),Z1601,Z1601⟩,Z2635,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4259,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1054,(R Z5440 u120 120),Z1054,Z1054⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7252 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z364 71),Z4645,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1253 57),Z5626,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2171,(R Z7735 u28 28),Z2171,Z2171⟩,(R u126 Z3302 126)⟩,⟨⟨Z644,(R Z4893 u76 76),Z644,Z644⟩,⟨Z1485,(R Z5836 u120 120),Z1485,Z1485⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3566⟩,⟨⟨(R u65 Z856 65),Z5297,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1642,Z6889,Z1642,Z1642⟩,Z2666,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4339,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5485 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z7364,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5652,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7788,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3341⟩,⟨⟨Z705,Z5209,Z705,Z705⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5867 u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R u121 (R u117 Z2538 117) 121),Z3613⟩,⟨⟨(R u84 Z901 84),Z5322,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1674 1),Z6919,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u84 Z2701 84),Z3840⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4431,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1158 71),Z5511,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,Z7510,Z2035,Z2035⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z4793 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1372,(R Z5697 u100 100),Z1372,Z1372⟩,(R (R Z2342 u110 110) u125 125),Z3425⟩,⟨⟨(R u71 Z745 71),(R Z5232 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z6226,Z1581,Z1581⟩,(R u54 Z2579 54),Z3649⟩,⟨⟨Z943,(R Z5357 u100 100),Z943,Z943⟩,⟨(R Z1738 u38 38),Z6962,(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2831,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4017 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z5376,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1756 102),Z6981,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z303 7),(R Z4459 u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),(R Z5527 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u38 38),(R Z7526 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u78 Z485 78),(R Z4803 u76 76),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1379,(R (R Z5706 u100 100) u120 120),Z1379,Z1379⟩,Z2401,Z3439⟩,⟨⟨Z754,Z5239,Z754,Z754⟩,⟨Z1586,(R Z6362 u28 28),Z1586,Z1586⟩,(R Z2608 u118 118),Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4227,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1011 84),(R Z5415 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1824,(R Z7097 u28 28),Z1824,Z1824⟩,(R u54 Z2890 54)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4577 u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1213 84),(R Z5584 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7646 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3246⟩,⟨⟨Z615,(R (R (R Z4846 u76 76) u100 100) u120 120),Z615,Z615⟩,⟨(R u84 Z1438 84),Z5818,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2437,Z3506⟩,⟨⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R Z6562 u28 28),Z1606,Z1606⟩,Z2645,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4284,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1067 117),(R (R Z5451 u100 100) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u102 Z1954 102),Z7314,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z369 71),(R Z4664 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5633,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z7752 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3319⟩,⟨⟨(R u78 Z683 78),Z5195,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1497 u125 125),(R Z5844 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u108 Z2497 108),Z3574⟩,⟨⟨Z881,(R Z5304 u120 120),Z881,Z881⟩,⟨Z1653,Z6894,Z1653,Z1653⟩,Z2672,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4360 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),Z5494,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1998,(R Z7424 u28 28),Z1998,Z1998⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z431 65),(R Z4768 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z5681 u100 100),Z1339,Z1339⟩,Z2295,Z3378⟩,⟨⟨(R u7 Z716 7),Z5216,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1557,Z6054,Z1557,Z1557⟩,(R u121 Z2548 121),Z3619⟩,⟨⟨(R u84 Z906 84),Z5330,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1698 65),Z6926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2761 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4031 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5394 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1768,(R Z6994 u28 28),Z1768,Z1768⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z312 7),(R Z4489 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1182,Z5545,Z1182,Z1182⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z7578 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u126 Z3203 126)⟩,⟨⟨Z499,(R Z4812 u76 76),Z499,Z499⟩,⟨Z1390,Z5768,Z1390,Z1390⟩,Z2411,Z3447⟩,⟨⟨Z778,Z5246,Z778,Z778⟩,⟨Z1591,Z6406,Z1591,Z1591⟩,Z2613,Z3689⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4241 u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 (R u68 Z1015 68) 84),Z5423,(R u84 (R u68 Z1015 68) 84),(R u84 (R u68 Z1015 68) 84)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z7132 u28 28),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z338 7),Z4623,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R (R Z5595 u100 100) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7689 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u78 Z626 78),(R Z4877 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5825 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u107 Z2444 107),Z3524⟩,⟨⟨(R u65 Z843 65),Z5287,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6682,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2656,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4301 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5468,Z1079,Z1079⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z7334,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),(R Z4684 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5640 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7762 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3325⟩,⟨⟨(R u78 Z692 78),Z5201,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 Z1533 126),(R Z5854 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2504 u110 110),Z3589⟩,⟨⟨(R Z888 u20 20),(R Z5311 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1657,Z6899,Z1657,Z1657⟩,Z2680,Z3823⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4391,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5500 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z7448 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z450,(R (R Z4772 u76 76) u100 100),Z450,Z450⟩,⟨(R Z1362 u28 28),(R Z5686 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2318 u46 46) u61 61),Z3385⟩,⟨⟨(R u7 Z723 7),Z5221,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,Z6114,Z1566,Z1566⟩,(R u54 Z2561 54),Z3635⟩,⟨⟨Z915,(R Z5340 u100 100),Z915,Z915⟩,⟨Z1706,Z6947,Z1706,Z1706⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4192,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R Z5400 u120 120),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R Z1790 u43 43),(R Z7000 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2869⟩,⟨⟨(R u71 Z321 71),(R Z4496 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R Z5563 u120 120),Z1197,Z1197⟩,⟨(R u57 Z2100 57),(R Z7591 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3231⟩,⟨⟨(R u107 Z535 107),(R Z4825 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1421,Z5777,Z1421,Z1421⟩,(R Z2426 u43 43),Z3488⟩,⟨⟨(R u78 Z788 78),(R Z5253 u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1597,(R Z6494 u28 28),Z1597,Z1597⟩,Z2626,Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5431 u100 100),Z1044,Z1044⟩,⟨(R u102 Z1899 102),Z7204,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4632,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1242 57),(R Z5614 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7695 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u78 Z632 78),(R (R Z4886 u76 76) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1473 u61 61),Z5830,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2463,Z3550⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z6886,Z1637,Z1637⟩,Z2661,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4315,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5481,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z7347,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018⟩,⟨⟨(R u65 Z415 65),(R Z4699 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z5645,Z1296,Z1296⟩,⟨(R u107 Z2228 107),Z7774,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3333⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5206,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 Z1541 126),(R Z5861 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2521 57),Z3596⟩,⟨⟨Z895,(R Z5315 u100 100),Z895,Z895⟩,⟨(R u1 Z1666 1),Z6906,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2690 u20 20),Z3833⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4411 u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1146 7),(R Z5507 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z7491 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z4781 u76 76) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1366 u28 28),(R Z5693 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2334,Z3413⟩,⟨⟨(R u71 Z739 71),Z5227,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1572,Z6162,Z1572,Z1572⟩,(R u54 Z2572 54),Z3644⟩,⟨⟨(R Z940 u20 20),(R Z5349 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1726,Z6957,Z1726,Z1726⟩,(R u62 (R u54 Z2790 54) 62),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4208 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1006 68) 84),Z5407,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R u107 Z1808 107),Z7026,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u54 Z2882 54)⟩,⟨⟨(R u71 Z326 71),Z4559,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5574 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),(R Z7596 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4835 u76 76) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1427,(R Z5786 u120 120),Z1427,Z1427⟩,Z2430,Z3500⟩,⟨⟨Z804,Z5269,Z804,Z804⟩,⟨Z1602,(R Z6538 u28 28),Z1602,Z1602⟩,Z2637,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4263,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z5441,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z7260,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4647,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1254 57),Z5627,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2177 108),(R Z7736 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3303 126)⟩,⟨⟨Z651,(R (R Z4895 u76 76) u120 120),Z651,Z651⟩,⟨Z1487,Z5837,Z1487,Z1487⟩,(R u108 Z2485 108),Z3568⟩,⟨⟨Z859,Z5298,Z859,Z859⟩,⟨Z1646,Z6890,Z1646,Z1646⟩,Z2667,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4343,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u118 118),Z5487,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z7365,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z424 65),Z4707,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5666 u100 100),Z1317,Z1317⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7789,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R Z5210 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5868,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u121 Z2541 121),Z3614⟩,⟨⟨(R u84 Z902 84),(R Z5324 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u84 Z2707 84),Z3854⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z4439,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1161 71),Z5515,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z7512 u28 28),Z2047,Z2047⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z473 78),(R Z4794 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1373,(R (R Z5699 u100 100) u120 120),Z1373,Z1373⟩,(R (R Z2344 u110 110) u125 125),Z3427⟩,⟨⟨(R u71 Z746 71),Z5233,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1582,(R Z6310 u28 28),Z1582,Z1582⟩,(R Z2584 u58 58),Z3653⟩,⟨⟨(R u84 Z944 84),(R Z5358 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1743 102),Z6965,(R u102 Z1743 102),(R u102 Z1743 102)⟩,Z2832,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4019 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R Z5379 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1757 102),(R Z6982 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u7 Z305 7),(R Z4460 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5529 u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,(R Z7529 u28 28),Z2055,Z2055⟩,(R u108 Z3117 108)⟩,⟨⟨Z486,(R Z4805 u76 76),Z486,Z486⟩,⟨Z1386,(R Z5707 u100 100),Z1386,Z1386⟩,Z2403,Z3443⟩,⟨⟨Z758,Z5241,Z758,Z758⟩,⟨Z1588,Z6370,Z1588,Z1588⟩,Z2610,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R Z5416 u120 120),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨Z1830,Z7107,Z1830,Z1830⟩,(R u54 Z2891 54)⟩,⟨⟨Z334,(R Z4579 u120 120),Z334,Z334⟩,⟨(R u84 Z1219 84),Z5586,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),(R Z7647 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3247⟩,⟨⟨Z618,(R Z4860 u76 76),Z618,Z618⟩,⟨(R Z1443 u76 76),(R Z5820 u120 120),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u107 Z2438 107),Z3517⟩,⟨⟨(R u1 Z823 1),Z5276,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z6566 u28 28),Z1614,Z1614⟩,Z2647,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R Z5452 u100 100),Z1070,Z1070⟩,⟨(R u102 Z1957 102),(R Z7322 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z370 71),Z4675,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z5635 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7753 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3321⟩,⟨⟨(R u78 Z684 78),(R Z5196 u100 100),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1498 u125 125),Z5845,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u108 Z2498 108),Z3575⟩,⟨⟨Z882,Z5305,Z882,Z882⟩,⟨Z1654,Z6895,Z1654,Z1654⟩,Z2674,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4367,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5496 u120 120),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z7445 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z436,(R Z4769 u76 76),Z436,Z436⟩,⟨Z1340,(R Z5682 u100 100),Z1340,Z1340⟩,Z2308,Z3380⟩,⟨⟨(R u7 Z719 7),Z5217,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z6058,Z1558,Z1558⟩,(R u121 (R u117 Z2550 117) 121),Z3620⟩,⟨⟨Z907,Z5334,Z907,Z907⟩,⟨(R u65 Z1700 65),Z6929,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2764 117),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4039 u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 (R u68 Z999 68) 84),Z5396,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1771,(R Z6995 u28 28),Z1771,Z1771⟩,(R u117 Z2865 117)⟩,⟨⟨(R u7 Z317 7),(R Z4491 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5548 u120 120),Z1184,Z1184⟩,⟨Z2083,(R Z7588 u28 28),Z2083,Z2083⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z515 u43 43),(R Z4813 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1391,(R Z5771 u120 120),Z1391,Z1391⟩,Z2415,Z3469⟩,⟨⟨(R Z780 u14 14),(R Z5248 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1592,(R Z6410 u28 28),Z1592,Z1592⟩,Z2619,Z3690⟩⟩,⟨⟨⟨Z35,(R Z4243 u120 120),Z35,Z35⟩,⟨(R u84 (R u68 Z1016 68) 84),Z5425,(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,⟨Z1871,Z7140,Z1871,Z1871⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z342 7),Z4627,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),(R Z5596 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7690 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z628 78),(R Z4878 u76 76),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5826,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u107 Z2446 107),Z3545⟩,⟨⟨(R u65 Z845 65),(R Z5289 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6710,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2657,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4303 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1080 54),(R Z5470 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z7337,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z396 1),Z4687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),Z5641,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z7768 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3326⟩,⟨⟨(R u78 Z695 78),Z5202,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1535 126),Z5855,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2507,Z3591⟩,⟨⟨(R u84 Z891 84),Z5312,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1658,Z6900,Z1658,Z1658⟩,Z2683,Z3824⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4392,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1139 7),Z5501,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z7456,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3057 121)⟩,⟨⟨Z454,(R Z4774 u76 76),Z454,Z454⟩,⟨(R Z1363 u28 28),(R Z5687 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2319 u46 46) u61 61),Z3386⟩,⟨⟨(R u7 Z725 7),Z5222,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1568,Z6126,Z1568,Z1568⟩,Z2564,Z3639⟩,⟨⟨Z917,Z5344,Z917,Z917⟩,⟨Z1712,(R Z6949 u28 28),Z1712,Z1712⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4195,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1003 84),Z5403,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1791 u43 43),Z7003,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 Z322 71),(R (R Z4501 u100 100) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1202,Z5565,Z1202,Z1202⟩,⟨(R u57 Z2102 57),(R Z7592 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u107 Z538 107),(R Z4830 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1422 84),Z5778,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2427 u43 43),Z3489⟩,⟨⟨(R u78 Z798 78),(R (R Z5255 u100 100) u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1598,Z6502,Z1598,Z1598⟩,Z2632,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4251,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),Z5433,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z7217 u28 28),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z362 71),(R Z4639 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z5616,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2164 108),(R Z7733 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u78 Z635 78),(R (R Z4891 u76 76) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1476,Z5831,Z1476,Z1476⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3563⟩,⟨⟨(R u65 Z853 65),(R Z5295 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1640,Z6887,Z1640,Z1640⟩,Z2663,Z3759⟩⟩,⟨⟨⟨(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),Z4319,(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100),(R (R (R u68 (R Z189 u67 67) 68) u76 76) u100 100)⟩,⟨(R u54 Z1089 54),Z5482,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1986 7),(R Z7356 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z418 65),(R Z4700 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5650 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),Z7777,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3337⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5207,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5862,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u57 Z2522 57),Z3611⟩,⟨⟨Z897,Z5317,Z897,Z897⟩,⟨(R u1 Z1668 1),Z6911,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2694,Z3835⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4412 u120 120),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1148 7),Z5508,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z7502 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3071⟩,⟨⟨(R Z462 u14 14),(R Z4782 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1368,(R (R Z5695 u100 100) u120 120),Z1368,Z1368⟩,Z2336,Z3415⟩,⟨⟨(R u71 Z740 71),Z5228,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1579,Z6190,Z1579,Z1579⟩,(R u54 Z2573 54),Z3645⟩,⟨⟨(R Z941 u20 20),Z5351,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1735 u38 38),Z6958,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2825,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R Z5409 u120 120),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7062,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2884⟩,⟨⟨(R u71 Z330 71),Z4567,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),Z5575,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),Z7600,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3243⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R Z4837 u76 76),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨(R u84 Z1429 84),(R Z5787 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u107 Z2432 107),Z3501⟩,⟨⟨(R Z809 u76 76),Z5270,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1603,(R Z6542 u28 28),Z1603,Z1603⟩,Z2640,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4268 u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z5442,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),Z7284,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4648,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1265 121),(R Z5629 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u110 110),(R Z7739 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z679 78),(R (R Z4901 u76 76) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1490,(R Z5840 u120 120),Z1490,Z1490⟩,(R u108 Z2486 108),Z3569⟩,⟨⟨Z864,(R Z5300 u120 120),Z864,Z864⟩,⟨Z1650,(R Z6891 u28 28),Z1650,Z1650⟩,Z2668,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4347,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1125 u118 118),Z5488,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),Z7377,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z427 65),(R Z4723 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5667 u100 100),Z1328,Z1328⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7818,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3373⟩,⟨⟨(R u7 Z710 7),Z5212,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5872 u120 120),Z1553,Z1553⟩,(R u121 Z2542 121),Z3615⟩,⟨⟨(R u84 Z903 84),Z5326,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R Z6922 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2713 u100 100) u120 120),Z3858⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4443,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1163 71),(R Z5518 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z7520,Z2048,Z2048⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z476,(R (R Z4796 u76 76) u120 120),Z476,Z476⟩,⟨Z1374,(R Z5700 u100 100),Z1374,Z1374⟩,(R (R Z2345 u110 110) u125 125),Z3428⟩,⟨⟨(R u71 Z748 71),Z5234,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1583,Z6342,Z1583,Z1583⟩,Z2589,Z3654⟩,⟨⟨(R u84 Z945 84),(R (R Z5360 u100 100) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1744 102),(R Z6972 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2834,(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4023 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,Z5381,Z958,Z958⟩,⟨Z1758,Z6990,Z1758,Z1758⟩,(R u117 Z2862 117)⟩,⟨⟨(R u7 Z309 7),Z4467,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5530 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2058 102),Z7534,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3119⟩,⟨⟨(R Z490 u76 76),(R Z4807 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1388,(R Z5765 u120 120),Z1388,Z1388⟩,Z2404,Z3445⟩,⟨⟨Z768,(R Z5244 u120 120),Z768,Z768⟩,⟨Z1589,Z6382,Z1589,Z1589⟩,(R Z2611 u118 118),Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),(R Z5419 u100 100),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z7108 u28 28),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,(R u54 Z2894 54)⟩,⟨⟨(R u7 Z336 7),Z4587,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R Z5592 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R Z7649 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3254⟩,⟨⟨(R Z620 u14 14),(R (R Z4865 u76 76) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1447,Z5822,Z1447,Z1447⟩,(R u107 Z2439 107),Z3519⟩,⟨⟨(R u1 Z825 1),Z5285,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6622,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2651,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4292,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5453 u100 100),Z1076,Z1076⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z7326,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R u121 Z1276 121),Z5637,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7760 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3322⟩,⟨⟨(R u78 Z686 78),Z5198,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1499 u125 125),(R Z5850 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u108 Z2499 108),Z3577⟩,⟨⟨Z884,Z5306,Z884,Z884⟩,⟨Z1655,Z6896,Z1655,Z1655⟩,Z2677,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4371,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5497,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z7446 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z440,(R Z4770 u76 76),Z440,Z440⟩,⟨Z1341,(R (R Z5684 u100 100) u120 120),Z1341,Z1341⟩,Z2310,Z3382⟩,⟨⟨(R u7 Z720 7),(R Z5219 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R Z6062 u28 28),Z1559,Z1559⟩,(R u121 (R u117 Z2551 117) 121),Z3632⟩,⟨⟨Z909,(R Z5337 u120 120),Z909,Z909⟩,⟨(R u65 Z1701 65),Z6931,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4040 u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1000 84),Z5397,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1787 u43 43),(R Z6996 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u71 Z318 71),(R Z4492 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1191,Z5550,Z1191,Z1191⟩,⟨(R u57 Z2089 57),(R Z7589 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨(R Z517 u43 43),(R Z4820 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1392,Z5774,Z1392,Z1392⟩,Z2417,Z3471⟩,⟨⟨(R Z782 u14 14),(R Z5250 u100 100),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1594,Z6442,Z1594,Z1594⟩,Z2620,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4244 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1018 84),(R Z5428 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7164,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z343 7),Z4628,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5597 u100 100),Z1235,Z1235⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z7691 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u78 Z629 78),(R (R Z4880 u76 76) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5827,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2451,Z3546⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1634,Z6884,Z1634,Z1634⟩,Z2658,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4304 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5471,Z1082,Z1082⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7338,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z5642,Z1282,Z1282⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7769,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3327⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5203,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5856,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u57 Z2509 57),Z3593⟩,⟨⟨(R u84 Z892 84),Z5313,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,Z6903,Z1659,Z1659⟩,(R Z2688 u20 20),Z3825⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4399,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1141 7),Z5502,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z7459,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z456,(R Z4776 u76 76),Z456,Z456⟩,⟨(R Z1364 u28 28),(R Z5688 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2320 u46 46) u61 61),Z3388⟩,⟨⟨(R u71 Z733 71),(R Z5223 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1569,(R Z6130 u28 28),Z1569,Z1569⟩,(R u54 Z2566 54),Z3641⟩,⟨⟨Z932,Z5346,Z932,Z932⟩,⟨Z1714,Z6950,Z1714,Z1714⟩,(R u62 (R u54 Z2783 54) 62),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4199,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R Z5405 u120 120),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u107 Z1802 107),Z7024,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u54 Z2879 54)⟩,⟨⟨(R u71 Z324 71),(R (R Z4503 u100 100) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),Z5566,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7594 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4831 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1424,(R Z5780 u120 120),Z1424,Z1424⟩,(R u107 Z2428 107),Z3491⟩,⟨⟨(R u78 Z799 78),(R Z5256 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1600,Z6526,Z1600,Z1600⟩,Z2634,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4255,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),Z5437,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1902 102),Z7227,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z363 71),(R Z4640 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5625,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),(R Z7734 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u126 Z3294 126)⟩,⟨⟨Z641,(R Z4892 u76 76),Z641,Z641⟩,⟨Z1484,(R Z5835 u120 120),Z1484,Z1484⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3564⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1641,Z6888,Z1641,Z1641⟩,Z2665,Z3760⟩⟩,⟨⟨⟨Z194,Z4331,Z194,Z194⟩,⟨Z1105,Z5483,Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z7357 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z421 65),Z4703,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5651 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),Z7780,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3339⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5208,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 Z1544 126),(R Z5866 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2535 121),Z3612⟩,⟨⟨Z899,Z5321,Z899,Z899⟩,⟨(R u1 Z1672 1),Z6918,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u84 Z2696 84),Z3837⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4419,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1149 7),(R Z5509 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z7506,Z2030,Z2030⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R Z465 u14 14),(R Z4783 u76 76),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1369,(R Z5696 u100 100),Z1369,Z1369⟩,Z2339,Z3424⟩,⟨⟨(R u71 Z742 71),Z5229,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1580,(R Z6194 u28 28),Z1580,Z1580⟩,Z2576,Z3647⟩,⟨⟨(R Z942 u20 20),(R Z5355 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1737 u38 38),(R Z6961 u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2830,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4223,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1009 84),Z5410,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1819,Z7083,Z1819,Z1819⟩,Z2885⟩,⟨⟨(R u71 Z331 71),Z4568,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5576,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7633 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3244⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4843 u76 76) u100 100),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨(R u84 Z1431 84),Z5788,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u107 Z2433 107),Z3503⟩,⟨⟨Z811,Z5271,Z811,Z811⟩,⟨Z1604,(R Z6550 u28 28),Z1604,Z1604⟩,Z2642,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4275,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5448 u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z7295,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4655,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1268 121),Z5631,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z7743 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u78 Z680 78),(R (R Z4902 u76 76) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1495 u125 125),Z5841,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u108 Z2487 108),Z3570⟩,⟨⟨Z869,Z5301,Z869,Z869⟩,⟨Z1651,Z6892,Z1651,Z1651⟩,Z2669,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4351,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5491 u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1996 7),Z7386,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z428 65),(R Z4724 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R (R Z5669 u100 100) u120 120),Z1336,Z1336⟩,⟨(R u108 Z2280 108),Z7820,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3375⟩,⟨⟨(R u7 Z713 7),Z5214,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,Z6046,Z1554,Z1554⟩,(R u121 (R u117 Z2544 117) 121),Z3616⟩,⟨⟨(R u84 Z904 84),Z5327,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),Z6923,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2757 117),Z3859⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),Z4447,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1165 71),Z5519,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u38 38),(R Z7523 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u78 Z483 78),(R Z4799 u76 76),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1377,(R Z5701 u100 100),Z1377,Z1377⟩,(R (R Z2346 u110 110) u125 125),Z3433⟩,⟨⟨(R u71 Z749 71),(R Z5235 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1584,Z6354,Z1584,Z1584⟩,Z2596,Z3656⟩,⟨⟨(R u84 Z947 84),(R Z5361 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,Z6976,Z1746,Z1746⟩,Z2842,(R Z3995 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27525 ok27525)
